import ZigLean.Conc.Phase
import ZigLean.Sep.Sync.ForkJoin
import ZigLean.Sep.Sync.StructRest

/-!
# A first phase of spawns and joins

A program may run helper threads before it makes its sync objects. Such a phase shares no word, so
`ForkJoin` describes it, and what comes next has its own protocol (`Conc/Phase.lean`, `phased`).
`first C` is `ForkJoin.proto C` for the first phase, with what a sync object's start needs
(`Quiet`): there is no atomic location and no waiter, and `main` alone spawned threads, each of which it
joined or still lists.

- **The rules of `main`** in the first phase, for every contract `C` and every second protocol `P₂`:
  `first_step` (its own code, which keeps the atomic locations), `first_spawn`, `first_join`. `First`
  is the state between them.
- **The switch**: `First.facts` is what the memory has after the last join, and `first_rest` runs the
  rest of `main` under `P₂`, from `P₂`'s ghost values for a joined thread.
- **A helper** (`first_kid`): its body is one thread's code with a thread triple.

A helper that spawns threads itself, or an atomic access in the first phase, is not covered.
-/

namespace Zig
namespace ForkJoin

open FAssn Conc Conc.Proto

/-- The children in a thread's list. -/
def kidsOf : FJ → List (ThreadId × FAssn)
  | .run _ ks .. => ks
  | _ => []

/-- The record of a thread that `main` joined. -/
abbrev joinedRec : ThreadRec := { spawner := 0, joined := true, joiner := some 0 }

/-- No atomic location, no waiter, and each thread but `main` is one that `main` joined (`S`), has in its
list or waits for (`x`: `main`'s state). -/
structure Quiet (x : FJ) (S : List ThreadId) (m : Mem) : Prop where
  atomics : m.atomics = #[]
  waiters : m.waiters = #[]
  old : ∀ u ∈ S, m.threads[u]? = some joinedRec
  known : ∀ u : ThreadId, u ≠ 0 → u < m.threads.size → u ∈ S ∨ (∃ k ∈ kidsOf x, k.1 = u) ∨
    ∃ K ks R a gv, x = .run K ks (some (u, R)) a gv ∧
      m.threads[u]? = some { spawner := 0, joined := false, joiner := some 0 }

/-- A thread's part and state, and the threads that `main` joined. -/
abbrev FG := (Res × FJ) × List ThreadId

variable {Tgt σ α γ₂ : Type} {C : Tgt → FAssn → FAssn → Prop} {m m' : Mem} {t : ThreadId}
  {r : Res} {n : Nat} {s : σ} {ks : List (ThreadId × FAssn)} {S : List ThreadId}

/-- **The first phase's protocol** (module doc). `main` alone joins, so the join order is the thread id. -/
noncomputable def first (C : Tgt → FAssn → FAssn → Prop) : Proto Tgt FG where
  inv G m := (proto C).inv (fun u => (G u).1) m ∧ Quiet (G 0).1.2 (G 0).2 m
  init tgt g := g.2 = [] ∧ (proto C).init tgt g.1
  fin g := (proto C).fin g.1
  strict := true
  joins g := (proto C).joins g.1

theorem upd_fst {α β : Type} (G : ThreadId → α × β) (t : ThreadId) (g : α × β) :
    (fun u => (upd G t g u).1) = upd (fun u => (G u).1) t g.1 := by
  funext u
  by_cases e : u = t
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e]

/-- A step of one thread's code has no stop, so its run is the same under every protocol of the same
mode. -/
theorem liftMem_move {γ γ' : Type} {P : Proto Tgt γ} {P' : Proto Tgt γ'} {x : MemM α}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {Q' : α → (ThreadId → γ') → Mem → Nat → Prop}
    {G : ThreadId → γ} {G' : ThreadId → γ'} (hs : P.strict = P'.strict) (hc' : P'.cost = none)
    (h : P.WP t (ConcM.liftMem x) Q G m n)
    (hQ : ∀ a m', (x.run m).run = some (.ok (a, m')) → m'.threads.size = m.threads.size →
      Q a G m' n → Q' a G' m' n) :
    P'.WP t (ConcM.liftMem x) Q' G' m n := by
  unfold WP ConcM.liftMem at h ⊢
  generalize he : (x.run m : ExceptT Error Option _) = y at h ⊢
  rcases y with _ | _ | ⟨a, m'⟩ <;> simp only [Safe] at h ⊢
  · exact .inl (.inr hc')
  · rwa [← hs]
  · exact ⟨h.1, hQ a m' he h.1 h.2⟩

/-! ## A helper -/

/-- **A helper's run** (module doc): its body is one thread's code `x` with a thread triple from the
contract, which keeps the atomic locations and the waiters. -/
theorem first_kid {dispatch : Tgt → ConcM Tgt Unit}
    (hk : ∀ tgt B K, C tgt B K → ∃ (α : Type) (x : MemM α),
      dispatch tgt = discard (ConcM.liftMem x) ∧ FTTriple B x (fun _ => K) ∧
      ∀ m a m', (x.run m).run = some (.ok (a, m')) → m'.atomics = m.atomics ∧ m'.waiters = m.waiters)
    (tgt : Tgt) (g : FG) (hg : (first C).init tgt g) (u : ThreadId) (G : ThreadId → FG)
    (m : Mem) (n : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (first C).inv G m) :
    (first C).WP u (dispatch tgt) ((first C).QKid u) G { m with current := u } n := by
  obtain ⟨-, B, K, _, hC, (rfl : _ = _), hb, hr⟩ := hg
  obtain ⟨⟨r, _⟩, S'⟩ := g
  cases hr
  obtain ⟨β, x, he, htt, hx⟩ := hk tgt B K hC
  rw [he]
  obtain ⟨hi, hq⟩ := hi
  have hi₀ : (proto C).inv (upd (fun v => (G v).1) u (r, .run K [])) { m with current := u } := by
    rw [show (r, FJ.run K []) = (fun v => (G v).1) u by simp only [hgu], upd_same]; exact stop hi u
  have hu0 : (0 : ThreadId) ≠ u := Nat.ne_of_lt hu
  refine WP.map (liftMem_move (P := proto C) (G := fun v => (G v).1) rfl rfl
    (wp_step_threads (Q := fun _ G₁ m' _ => ∃ r', K r' ∧ m'.threads = m.threads ∧
      (proto C).inv (upd G₁ u (r', .run K [])) m') htt hi₀ rfl hb
      fun _ _ r' _ hi' hk' _ hth => ⟨r', hk', hth, hi'⟩) ?_)
  rintro a m' hrun - ⟨r', hk', hth, hi'⟩
  obtain ⟨ha, hw⟩ := hx _ _ _ hrun
  obtain ⟨r₁, h1, hi₁⟩ := (kidPost_of (n := 0) () _ _ _ ⟨r', hk', hi'⟩).fin
  refine ⟨((r₁, .fin K), []), ⟨by rw [upd_fst]; exact hi₁, ?_⟩, K, {}, rfl, h1⟩
  rw [upd_ne _ _ hu0]
  exact ⟨ha.trans hq.atomics, hw.trans hq.waiters, by rw [hth]; exact hq.old,
    by rw [hth]; exact hq.known⟩

/-! ## `main` -/

/-- **`main` in the first phase**, between two of its steps: its part `r`, its children `ks` that it did
not join, and the threads `S` that it joined. -/
def First (C : Tgt → FAssn → FAssn → Prop) (G : ThreadId → Phased FG γ₂) (r : Res)
    (ks : List (ThreadId × FAssn)) (S : List ThreadId) (m : Mem) : Prop :=
  ∃ G₁, (∃ g, Early (first C) (upd G 0 (.old g S)) G₁ m.threads.size) ∧
    (first C).inv (upd G₁ 0 ((r, .run emp ks), S)) m

/-- **The start**: the one thread has the part `r`. -/
theorem First.start (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (ha : m.atomics = #[])
    (hw : m.waiters = #[]) (hb : m.born.size = 1) : First (γ₂ := γ₂) C (fun _ => .none) r [] [] m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have hinv : (proto C).inv (fun u => (upd (fun v => (G0 v, ([] : List ThreadId))) 0
      ((r, FJ.run emp []), []) u).1) m := by rw [upd_fst]; exact ForkJoin.start ho hth hb
  refine ⟨fun v => (G0 v, []), ⟨(G0 0, []), fun u hu => ?_, fun u => ?_⟩, hinv, ?_⟩
  · rw [h1] at hu; exact upd_ne _ _ (Nat.ne_of_gt hu)
  · by_cases e : u = 0
    · subst e; rw [upd_self]; exact ⟨rfl, nofun⟩
    · rw [upd_ne _ _ e]; trivial
  · rw [upd_self]
    exact ⟨ha, hw, nofun, fun u h0 hu => absurd (Nat.lt_one_iff.mp (h1 ▸ hu)) h0⟩

/-- **`main` at the start of a program with the globals `gs`**, which hold `E`
(`FOwned.start_globals`): in the first phase the globals are in `main`'s part. -/
theorem start_globals {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) {E : FAssn} (hE : (Mem.ofGlobals σ₀ gs).Knows E) {m : Mem}
    (hm : m = Mem.ofGlobals σ₀ gs) : ∃ r, (Backdrop E ⋆ plain) r ∧
      First (γ₂ := γ₂) C (fun _ => .none) r [] [] { m with current := 0 } ∧
      m.blocks.size = gs.length := by
  obtain ⟨rX, hX, ho, hpl, hth, ha, hw, hb⟩ := FOwned.start_globals hfit hE hm
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have hf : m.footprint = #[] := by rw [hm]; exact Mem.ofGlobals_footprint σ₀ gs
  rw [upd_self] at hpl
  generalize (⟨FHeap.empty, Know.none, Ghost.plain⟩ : Res) = p at ho hpl
  have hd : FHeap.Disjoint p.heap rX.heap := by
    have := ho.disj_rest (t := 0) (by show 0 < m.threads.size; rw [h1]; exact Nat.one_pos)
    rwa [upd_self] at this
  refine ⟨rsum p rX, sep_comm ⟨p, rX, hd, rfl, hpl, hX⟩, First.start ⟨⟨rsum p rX, ?_, ?_⟩,
    fun u _ => ?_, fun u hu => ?_, ho.csize, ho.conc, fun u => ?_, fun v => rfl⟩ hth ha hw
      (by rw [hm]; show (Mem.ofGlobals σ₀ gs).born.size = 1; rw [Mem.ofGlobals_eq]; rfl), hb⟩
  · show sepN m.threads.size _ _
    rw [h1]
    exact ⟨_, rnil, FHeap.disjoint_empty _, (rsum_rnil _).symm, by rw [partOf, upd_self],
      rfl, rfl, rfl⟩
  · obtain ⟨rT, hs, hh⟩ := ho.holds
    replace hs : sepN m.threads.size _ rT := hs
    rw [h1] at hs
    obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := hs
    obtain rfl : r₂ = rnil := Res.eq_of h₂.1 h₂.2.1 h₂.2.2
    obtain rfl : r₁ = p := by rw [h₁, upd_self]
    rw [show (⟨r₁.heap ∪ rnil.heap, _, _⟩ : Res) = r₁ from rsum_rnil _] at hh
    exact Holds.join hd (FHeap.disjoint_empty _)
      (by rw [show (⟨rX.heap ∪ rnil.heap, _, _⟩ : Res) = rX from rsum_rnil _]; exact hh)
  · exact ⟨fun e he => by simp [hf] at he, fun e he => by simp [hf] at he⟩
  · have hu : m.threads.size ≤ u := hu
    rw [upd_ne _ _ (by rw [h1] at hu; unfold ThreadId at *; omega)]; exact ⟨rfl, rfl, rfl⟩
  · have h0 := ho.noCur.1 0
    rw [upd_self] at h0
    by_cases e : u = 0
    · subst e; rw [upd_self]; exact Res.noCur_rsum h0 ho.noCur.2
    · rw [upd_ne _ _ e]; exact fun _ => rfl

section Main

variable {P₂ : Proto Tgt γ₂} {gN gE : γ₂} {G : ThreadId → Phased FG γ₂} (hs : true = P₂.strict)

include hs in
/-- **A step of `main`'s own code** in the first phase, which keeps the atomic locations and the
waiters; the continuation gets its run. -/
theorem first_step {x : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Phased FG γ₂) → Mem → Nat → Prop} (ht : FTTriple Pa x Qa)
    (hx : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters)
    (hi : First C G r ks S m) (hc : m.current = 0) (hp : Pa r)
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → First C G r' ks S m' → Qa a r' →
      m'.current = 0 → Q a G m' n) :
    (phased (first C) P₂ gN gE).WP 0 (ConcM.liftMem x) Q G m n := by
  obtain ⟨G₁, hE, hi, hq⟩ := hi
  rw [upd_fst] at hi
  rw [upd_self] at hq
  refine liftMem_move (P := proto C) (G := fun u => (G₁ u).1) hs rfl
    (wp_step_threads (Q := fun a G₁' m' _ => ∃ r', Qa a r' ∧ m'.current = 0 ∧ m'.threads = m.threads ∧
      (proto C).inv (upd G₁' 0 (r', .run emp ks)) m') ht hi hc hp
      fun _ _ r' _ h4 h1 h2 h3 => ⟨r', h1, h2, h3, h4⟩) ?_
  rintro a m' hrun - ⟨r', h1, h2, h3, h4⟩
  obtain ⟨ha, hw⟩ := hx _ _ hrun
  refine h a m' r' hrun ⟨G₁, by rw [h3]; exact hE, by rw [upd_fst]; exact h4, ?_⟩ h1 h2
  rw [upd_self]
  exact ⟨ha.trans hq.atomics, hw.trans hq.waiters, by rw [h3]; exact hq.old,
    by rw [h3]; exact hq.known⟩

variable (hr : ∀ G₁ G₂ m, (first C).rank G₁ m = P₂.rank G₂ m) (hf : false = P₂.spawnFails)
include hs hr hf

/-- **A spawn of a helper** `tgt` with the contract `B`, `R`, as `ForkJoin.wp_spawn`. The new thread `c`
is the first one that `main` does not know yet. -/
theorem first_spawn {tgt : Tgt} {Pa A B R : FAssn} (hC : C tgt B R)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Phased FG γ₂) → Mem → Nat → Prop}
    (hi : First C G r ks S m) (hp : Pa r) (hu : EUpd Pa (B ⋆ A))
    (h : ∀ k G' m' r' (c : ThreadId), n = k + 1 → First C G' r' ((c, R) :: ks) S m' → A r' →
      m'.current = 0 → 0 < c → (∀ u : ThreadId, u ≠ 0 → u < c → u ∈ S ∨ ∃ k ∈ ks, k.1 = u) →
      Q (.ok c, s) G' m' k) :
    (phased (first C) P₂ gN gE).WP 0
      ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  replace hu : EUpd Pa (A ⋆ B) := hu.trans (.of_imp fun _ h => sep_comm h)
  obtain ⟨G₁, hE, hi⟩ := hi
  have hwp : (first C).WP 0 ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s)
      (fun a G₁' m' d => ∃ (c : ThreadId) (r' : Res), a = (.ok c, s) ∧ n = d + 1 ∧
        (first C).inv (upd G₁' 0 ((r', .run emp ((c, R) :: ks)), S)) m' ∧ A r' ∧ m'.current = 0 ∧
        0 < c ∧ ∀ u : ThreadId, u ≠ 0 → u < c → u ∈ S ∨ ∃ k ∈ ks, k.1 = u) G₁ m n := by
    refine WP.spawnC_after fun k hk => ⟨_, hi, fun G₂ m₂ hg hi₂ => ?_⟩
    obtain ⟨hi₂, hq⟩ := hi₂
    rw [hg] at hq
    have key : ∀ c m', (Thread.fork.run { m₂ with current := 0 }).run = some (.ok (c, m')) →
        ∃ r₁ r₂, A r₁ ∧ B r₂ ∧ m'.current = 0 ∧ 0 < c ∧
          (∀ u : ThreadId, u ≠ 0 → u < c → u ∈ S ∨ ∃ k ∈ ks, k.1 = u) ∧
          (first C).inv (upd (upd G₂ c ((r₂, .run R []), [])) 0
            ((r₁, .run emp ((c, R) :: ks)), S)) m' := fun c m' hf => by
      obtain ⟨r₁, r₂, h1, h2, hcur, -, hi'⟩ := spawned (R := R) (a := {}) (by rw [hg]) hi₂ hp hu rfl hf
      have h0 : 0 < m₂.threads.size := let ⟨_, hR⟩ := rel hi₂; (Array.getElem?_eq_some_iff.mp hR.root).1
      obtain ⟨hc, hm⟩ := fork_eq hf
      have hkn : ∀ u : ThreadId, u ≠ 0 → u < m₂.threads.size → u ∈ S ∨ ∃ k ∈ ks, k.1 = u :=
        fun u h1 h2 => (hq.known u h1 h2).imp_right fun h => h.resolve_right fun ⟨_, _, _, _, _, h, _⟩ => by cases h
      refine ⟨r₁, r₂, h1, h2, hcur, by rw [hc]; exact h0, by rw [hc]; exact hkn, ?_, ?_⟩
      · rw [upd_fst, upd_fst]; exact hi'
      · rw [upd_self]
        have hth : m'.threads = m₂.threads.push { spawner := 0, joined := false } := by rw [hm]
        refine ⟨by rw [hm]; exact hq.atomics, by rw [hm]; exact hq.waiters, fun u hu => ?_,
          fun u hu0 hu => ?_⟩
        · have h := hq.old u hu
          have hl := (Array.getElem?_eq_some_iff.mp h).1
          rw [hth, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hl)]; exact h
        · rw [hth, Array.size_push] at hu
          by_cases e : u = m₂.threads.size
          · exact .inr (.inl ⟨_, List.mem_cons_self .., by rw [hc]; exact e.symm⟩)
          · rcases hkn u hu0 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) e) with h | ⟨k, h, h'⟩
            · exact .inl h
            · exact .inr (.inl ⟨k, List.mem_cons_of_mem _ h, h'⟩)
    refine ⟨?_, fun c m' hf => ?_⟩
    · obtain ⟨_, r₂, -, h2, -⟩ := key _ _ (forkWith_run ..)
      exact ⟨((r₂, .run R []), []), rfl, B, R, {}, hC, rfl, h2, rfl⟩
    · obtain ⟨r₁, r₂, h1, h2, hc, h0, hkn, hi'⟩ := key c m' hf
      exact ⟨((r₂, .run R []), []), ⟨rfl, B, R, {}, hC, rfl, h2, rfl⟩, c, r₁, rfl, hk, hi', h1, hc, h0, hkn⟩
  refine WP.mono ?_ (WP.phase₁ (P₂ := P₂) (gN := gN) (gE := gE) hs hr hf rfl hE hwp)
  rintro _ G' m' d ⟨G₁', hE', c, r', rfl, hk, hi', h1, hc, h0, hkn⟩
  exact h d G' m' r' c hk ⟨G₁', hE', hi'⟩ h1 hc h0 hkn

/-- **A join of a helper** in `main`'s list, as `ForkJoin.wp_join`: `main` knows that it has ended. -/
theorem first_join {u : ThreadId} {Pa R : FAssn} {ks' : List (ThreadId × FAssn)}
    {Q : Unit × σ → (ThreadId → Phased FG γ₂) → Mem → Nat → Prop}
    (hi : First C G r ks S m) (hcur : m.current = 0) (hk : ks.Perm ((u, R) :: ks')) (hp : Pa r)
    (h : ∀ k G' m' r', n = k + 1 → First C G' r' ks' (u :: S) m' → (Pa ⋆ R) r' → m'.current = 0 →
      Q ((), s) G' m' k) :
    (phased (first C) P₂ gN gE).WP 0 ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨G₁, hE, hi⟩ := hi
  obtain ⟨hi, hq⟩ := hi
  rw [upd_fst] at hi
  rw [upd_self] at hq
  have hwp : (first C).WP 0 ((joinC u : CM Tgt σ Unit).run s)
      (fun a G₁' m' d => ∃ r', a = ((), s) ∧ n = d + 1 ∧
        (first C).inv (upd G₁' 0 ((r', .run emp ks'), u :: S)) m' ∧ (Pa ⋆ R) r' ∧ m'.current = 0)
      G₁ m n := by
    obtain ⟨M, hi, hcov, hb⟩ := hi
    have hR := (inv_iff.mp hi).2.2.2
    rw [upd_snd] at hR
    obtain ⟨hlt, hr₀, -⟩ := hR.kid _ _ _ _ _ _ (upd_self _ _ _) u R
      (hk.mem_iff.mpr (List.mem_cons_self ..))
    have hul := (Array.getElem?_eq_some_iff.mp hr₀).1
    have hc₀ := hR.claim (upd_self _ _ _) hk
    rw [upd_upd] at hc₀
    refine WP.joinC hr₀ (handleOpen_own hr₀ hcur.symm rfl) (by rw [hcur]; exact Nat.ne_of_gt hlt)
      fun k hk' => ⟨((r, .run emp ks' (some (u, R))), S), ⟨by
        rw [upd_fst]; exact claimed_inv hi (ok_of hi hcov) hb hcur hr₀ hc₀, ?_⟩, fun G₂ m₂ hg hi₂ => ?_⟩
    · rw [upd_self]
      refine ⟨hq.atomics, hq.waiters, fun v hv => ?_, fun v hv0 hv => ?_⟩
      · rw [claimed_ne fun e => by subst e; have := hq.old _ hv; rw [hr₀] at this; cases this]
        exact hq.old v hv
      · rw [claimed_size] at hv
        rcases hq.known v hv0 hv with h | ⟨k, h, rfl⟩ | ⟨_, _, _, _, _, h, hr'⟩
        · exact .inl h
        · rcases List.mem_cons.mp (hk.mem_iff.mp h) with rfl | h
          · exact .inr (.inr ⟨_, _, _, _, _, rfl, by rw [claimed_rec hr₀, hcur]⟩)
          · exact .inr (.inl ⟨k, h, rfl⟩)
        · cases h
    obtain ⟨hi₂, hq₂⟩ := hi₂
    rw [hg] at hq₂
    have hg' : (fun v => (G₂ v).1) 0 = (r, .run emp ks' (some (u, R))) := by simp only [hg]
    obtain ⟨-, ⟨s₁, hr₁⟩, -, hv⟩ := waits hi₂ hg'
    obtain rfl : s₁ = 0 := by
      rcases hq₂.known u (Nat.ne_of_gt hlt) (Array.getElem?_eq_some_iff.mp hr₁).1 with h | ⟨k, h, e⟩ |
        ⟨_, _, _, _, _, -, h⟩
      · have := hq₂.old u h; rw [hr₁] at this; cases this
      · obtain ⟨_, hR₂⟩ := rel hi₂
        have := (hR₂.kid 0 _ _ _ _ _ (congrArg Prod.snd hg') k.1 k.2 h).2.1
        rw [e, hr₁] at this; cases this
      · rw [hr₁] at h; cases h; rfl
    refine ⟨fun _ => ⟨hlt, (Array.getElem?_eq_some_iff.mp hr₁).1, ⟨_, _, _, _, _, rfl⟩, hv⟩,
      fun hfin m' hjn => ?_⟩
    obtain ⟨r', M', h1, h2, -, h4, h5, h6, -⟩ := waited (Nat.ne_of_gt hlt) hi₂ hg' hp hfin hjn
    refine ⟨r', rfl, hk', ⟨by rw [upd_fst]; exact inv_mk h4 h5 h6, ?_⟩, h1, h2⟩
    rw [upd_self]
    have hul := (Array.getElem?_eq_some_iff.mp hr₁).1
    have hth := (join_threads (m := { m₂ with current := 0 }) hr₁ hjn).2
    obtain ⟨_, -, -, hm'⟩ := join_eq hjn
    refine ⟨by rw [hm']; exact hq₂.atomics, by rw [hm']; exact hq₂.waiters, fun v hv => ?_,
      fun v hv0 hv => ?_⟩
    · rw [hth]
      by_cases e : v = u
      · subst e; exact Array.getElem?_setIfInBounds_self_of_lt hul
      · rw [Array.getElem?_setIfInBounds_ne (Ne.symm e)]
        exact hq₂.old v ((List.mem_cons.mp hv).resolve_left e)
    · rw [hth, Array.size_setIfInBounds] at hv
      rcases hq₂.known v hv0 hv with h | ⟨k, h, rfl⟩ | ⟨_, _, _, _, _, h, hr'⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr (.inl ⟨k, h, rfl⟩)
      · cases h; exact .inl (List.mem_cons_self ..)
  refine WP.mono ?_ (WP.phaseJoin (P₂ := P₂) (gN := gN) (gE := gE) hs hr hf rfl hE hwp)
  rintro _ G' m' d ⟨G₁', hE', r', rfl, hk', hi', h1, hc⟩
  exact h d G' m' r' hk' ⟨G₁', hE', hi'⟩ h1 hc

end Main

/-! ## The switch -/

/-- **What `main` has after its last join**: the only part, no atomic location and no waiter, and every
thread but itself is one that it joined. -/
theorem First.facts {G : ThreadId → Phased FG γ₂} (hi : First C G r [] S m) :
    FOwned (upd (fun _ => rnil) 0 r) rnil m ∧ m.atomics = #[] ∧ m.waiters = #[] ∧
      m.threads[0]? = some { spawner := 0, joined := true } ∧
      (∀ u ∈ S, m.threads[u]? = some joinedRec) ∧
      ∀ u : ThreadId, u ≠ 0 → u < m.threads.size → u ∈ S := by
  obtain ⟨G₁, -, hi, hq⟩ := hi
  rw [upd_fst] at hi
  rw [upd_self] at hq
  obtain ⟨M, hi, -⟩ := hi
  obtain ⟨ho, -, -, hR⟩ := inv_iff.mp hi
  have hroot := hR.root
  have hall : ∀ u : ThreadId, u ≠ 0 → u < m.threads.size → u ∈ S := fun u h0 hu =>
    (hq.known u h0 hu).resolve_right fun h => by
      rcases h with ⟨_, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ <;> cases h
  refine ⟨?_, hq.atomics, hq.waiters, hroot, hq.old, hall⟩
  have ht : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hroot).1
  have e : ScWords.own (upd (fun u => (G₁ u).1) 0 (r, .run emp [])) m = upd (fun _ => rnil) 0 r := by
    rw [ScWords.own_upd ⟨ht, by simp [Mem.goneB]⟩]
    funext u
    by_cases h0 : u = 0
    · subst h0; rw [upd_self, upd_self]
    · rw [upd_ne _ _ h0, upd_ne _ _ h0]
      unfold ScWords.own
      by_cases hu : u < m.threads.size
      · have := hq.old u (hall u h0 hu)
        simp [Mem.goneB, this, h0]
      · simp [hu]
  rwa [e] at ho

/-- **What `main`'s part knows, the next protocol's rest may know too** (the environment `E` of its sync
objects, which `main`'s part has since the start, `start_globals`). -/
theorem know_rest {own : ThreadId → Res} {E : FAssn} (ho : FOwned own rnil m)
    (ht : t < m.threads.size) (hE : (Backdrop E ⋆ fun _ => True) (own t)) :
    ∃ rG, Backdrop E rG ∧ FOwned own rG m := by
  obtain ⟨rR, -, -, hp⟩ := ho.part ht
  obtain ⟨r₁, r₂, -, he, ⟨-, hk⟩, -⟩ := hE
  have hs : Know.Sub r₁.know m.kn := by have := hp.know; rw [he] at this; exact this.left
  obtain ⟨rT, h1, hh⟩ := ho.holds
  exact ⟨⟨FHeap.empty, r₁.know, Ghost.unit⟩, ⟨rfl, hk⟩,
    ⟨rT, h1, hh.disj, hh.heap, hh.know, hs, hh.ghost⟩, ho.owns, ho.outside, ho.csize, ho.conc,
    ho.noCur⟩

/-- **The rest of `main`** runs under `P₂` once it joined all its threads: `P₂`'s ghost values are `gE`
at the joined threads and `gN` at every later one. -/
theorem first_rest {P₂ : Proto Tgt γ₂} {gN gE : γ₂} {G : ThreadId → Phased FG γ₂}
    (hE : P₂.fin gE) (hc₂ : P₂.cost = none) (hi : First C G r [] S m) {x : ConcM Tgt α}
    {Q : α → (ThreadId → γ₂) → Mem → Nat → Prop}
    (h : ∀ G₂, (∀ g, upd G₂ 0 g = upd (fun u => if u < m.threads.size then gE else gN) 0 g) →
      P₂.WP 0 x Q G₂ m n) :
    (phased (first C) P₂ gN gE).WP 0 x (fun a _ m' d => ∃ G₂, Q a G₂ m' d) G m n := by
  have hall := hi.facts.2.2.2.2.2
  obtain ⟨G₁, ⟨g, hE'⟩, -⟩ := hi
  obtain ⟨h1, h2⟩ := hE'.late (gN := gN) (gE := gE) hall
  exact WP.mono (fun _ _ _ _ h => ⟨_, h.2⟩) (WP.phase₂ hE hc₂ h1 (h _ h2))

end ForkJoin
end Zig
