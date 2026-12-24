import SpawnFailure.Gen
import ZigLean.Sep.Thread.ThreadSpawn
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Fsym.AutoWP

/-!
# `groupAsync`: the same result for assignment and caller fallback

`groupAsync(io, v)` (`spawn_failure.zig`, fresh Zig 0.16.0 AIR translated with
`--spawn-policy fallible`) zeroes `out`, calls `group.async(io, writeWorker, .{ &out, v })`,
awaits the group and returns `out`. Under the fallible policy `Group.async` either assigns a
child (thread 1, recorded in the group) or runs `writeWorker(&out, v)` in the caller before
returning. The caller's budget `Mem.spawnLimit` can force the fallback.

`afterAsync_spec` proves that both outcomes of the choice establish one post (`AfterAsync`):
`main` then either owns `out = v` (fallback) or has handed `out` to the recorded child
(assignment). From there `await_spec` proves the declared result contract `QM`: the result is
`.ok v` and every thread is joined. `groupAsync_spec` and `groupAsync_safe` lift this to every
schedule, every failure oracle, every initial budget and every placement: the contract is
quantified over the failure policy rather than proved for one selected outcome.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`): each thread
owns whole stack blocks (their bytes and full extents), the threads' parts are `FOwned`, `out`
moves to the child at the spawn (`FOwned.fork`) and back at the join (`FOwned.join`); the group
table's steps keep the parts (`FOwned.keep`).

`main` and the child are each one `fsym` walk. The protocol's steps are rules about the
invariant, passed as hints: `wp_async` (both outcomes, from `afterAsync_spec`) and `wp_await`
(from `await_spec`) at `main`'s stops; `writeWorker_spec`, `kid_done` and `joined_of` in the
child. The fallback's own write is a walk too (`fallback_inv`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn SpawnFailure

namespace SpawnFailure.Group

theorem writeWorker_eq (x : Ptr) (v : BitVec 32) :
    writeWorker x v = Zig.store (α := BitVec 32) 4 x v := by
  unfold writeWorker
  simp [StateT.run'_eq, StateT.run_monadLift]

/-- A `u32` stack block `b` at `x` (address `A`) that holds `w`, with its full extent. -/
abbrev flagA (x : Ptr) (A : Nat) (b : BlockId) (w : BitVec 32) : FAssn :=
  up (bytesAt x A 4 .stack (Enc.encode w)) ⋆ bext b 4 .stack

/-- A flag holds no read share, so a join that returns one gathers none (`FOwned.join`). -/
theorem flagA_unshared (x : Ptr) (A : Nat) (b : BlockId) (w : BitVec 32) :
    (flagA x A b w).Unshared :=
  .sep (.up _) (.bext _ _ _)

theorem wr (v w : BitVec 32) : writeBytes (Enc.encode v) 0 (Enc.encode w) = Enc.encode w :=
  writeBytes_all (by rw [LawfulEnc.size_encode_u32, LawfulEnc.size_encode_u32])

/-- The load of the `u32` that a block holds. -/
theorem flagA_load {x : Ptr} {A : Nat} {b : BlockId} {w : BitVec 32} (hxb : x.block = some b)
    (hx0 : x.off = 0) (hA : A % 4 = 0) :
    FTTriple (flagA x A b w) (Zig.load (BitVec 32) 4 x) (fun r => ⟪r = w⟫ ⋆ flagA x A b w) := by
  fsym [FTotalTriple.loadBlock (T := BitVec 32) (A := A) (S := 4) (K := .stack) (al := 4) hxb
    (by decide) (by rw [LawfulEnc.size_encode_u32]; decide) (LawfulEnc.decode_extract w)
    (by simp [hx0, hA])]

/-- `writeWorker(x, v)` writes `v` to the `u32` block that it owns. -/
theorem writeWorker_spec {x : Ptr} {A : Nat} {b : BlockId} {w : BitVec 32} (v : BitVec 32)
    (hxb : x.block = some b) (hx0 : x.off = 0) (hA : A % 4 = 0) :
    FTTriple (flagA x A b w) (writeWorker x v) (fun _ => flagA x A b v) := by
  rw [writeWorker_eq]
  refine (by fsym : FTTriple (flagA x A b w) _ _).post fun _ _ h => ?_
  rwa [wr] at h

/-- **The start of `main`** with any budget, as the facts a `WP` walk of `main` needs
(`FOwned.start0_facts` with the budget `lim`): the parts, the plain mode, one thread, no atomic
location, no waiter, no block, no group. -/
theorem start_facts (σ : Placement) (lim : Option Nat) :
    FOwned (upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩) rnil
      { ({ mem0 σ with spawnLimit := lim } : Mem) with current := 0 } ∧
    plain (upd (fun _ => rnil) 0 ⟨FHeap.empty, Know.none, Ghost.plain⟩ 0) ∧
    ({ mem0 σ with spawnLimit := lim } : Mem).threads = #[{ spawner := 0, joined := true }] ∧
    ({ mem0 σ with spawnLimit := lim } : Mem).atomics = #[] ∧
    ({ mem0 σ with spawnLimit := lim } : Mem).waiters = #[] ∧
    ({ mem0 σ with spawnLimit := lim } : Mem).blocks.size = 0 ∧
    ({ mem0 σ with spawnLimit := lim } : Mem).groups = #[] := by
  obtain ⟨hw, hl, hf⟩ := Mem.ofGlobals_nil σ
  have := (FOwned.start_plain (m := ({ mem0 σ with spawnLimit := lim } : Mem)) rfl rfl hw hl
    (Mem.MsgCov.of_atomics rfl) Nat.one_pos).current 0
  have hf' : ({ mem0 σ with spawnLimit := lim } : Mem).fheap = FHeap.empty := hf
  rw [hf'] at this
  exact ⟨this, by rw [upd_self]; exact plain_intro, rfl, rfl, rfl, rfl, rfl⟩

/-- The initial `Io.Group` (the model handle `Zig.IoGroup`). -/
def group0 : IoGroup := .init

theorem enc_group : (Enc.encode group0).size = 16 := LawfulEnc.size_encode group0

/-- The two blocks of `groupAsync`: `out` and the `Io.Group`, with their block ids and
addresses. -/
structure Blks where
  x : Ptr
  g : Ptr
  kx : BlockId
  kg : BlockId
  ax : Nat
  ag : Nat

def Blks.Ok (B : Blks) : Prop :=
  B.x.block = some B.kx ∧ B.g.block = some B.kg ∧ B.x.off = 0 ∧ B.g.off = 0 ∧ B.ax % 4 = 0

/-- The `Io.Group`'s block. -/
def grpA (B : Blks) : FAssn := FAssn.ex fun bs : Array Byte =>
  ⟪bs.size = 16⟫ ⋆ (up (bytesAt B.g B.ag 16 .stack bs) ⋆ bext B.kg 16 .stack)

/-! ## Protocol -/

/-- Where `main` is: no task was assigned (`solo`, `out = w`), the task is thread 1 in the
group (`async`), `Group.await` took thread 1 from the group (`taken`), or joined it (`joined`). -/
inductive Ph where
  | solo | async | taken | joined
  deriving DecidableEq

inductive Gh where
  | none
  /-- `main` at `ph`: it owns `r`; `w` is `out` in `solo`. -/
  | main (ph : Ph) (w : BitVec 32) (r : Res) (B : Blks)
  /-- A child: it owns `r`, the `u32` at `x` (address `ax`); `done`: it wrote `v`. -/
  | kid (r : Res) (x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool)

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main _ _ r _ | .kid r _ _ _ _ => r
  | .none => rnil

/-- A child's part: its `u32` block, with `v` when it is done. -/
def KidA (x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool) : FAssn :=
  FAssn.ex fun b : BlockId => ⟪x.block = some b ∧ x.off = 0 ∧ ax % 4 = 0⟫ ⋆
    flagA x ax b (if done then v else 0)

variable (v : BitVec 32)

/-- `main`'s part at each phase. -/
def MainA (B : Blks) (w : BitVec 32) : Ph → FAssn
  | .solo => flagA B.x B.ax B.kx w ⋆ grpA B
  | .async | .taken => grpA B
  | .joined => flagA B.x B.ax B.kx v ⋆ grpA B

/-- The thread record of child `u` (an assigned or a deferred task, `gated`). -/
def KidRec (m : Mem) (u : ThreadId) (joined : Bool) : Prop :=
  ∃ gt, m.threads[u]? = some { spawner := 0, joined, gated := gt }

/-- The threads and the group at each phase of `main`. -/
def Shape (B : Blks) (G : ThreadId → Gh) (m : Mem) : Ph → Prop
  | .solo => m.threads.size = 1 ∧ m.groups = #[] ∧ ∀ u, 1 ≤ u → G u = .none
  | .async => m.threads.size = 2 ∧ KidRec m 1 false ∧ m.groups = #[(B.g, .task 1)] ∧
      (∃ r d, G 1 = .kid r B.x B.ax v d) ∧ ∀ u, 2 ≤ u → G u = .none
  | .taken => m.threads.size = 2 ∧ KidRec m 1 false ∧ m.groups = #[(B.g, .awaiter 0)] ∧
      (∃ r d, G 1 = .kid r B.x B.ax v d) ∧ ∀ u, 2 ≤ u → G u = .none
  | .joined => m.threads.size = 2 ∧ KidRec m 1 true ∧ m.groups = #[] ∧
      (∃ r, G 1 = .kid r B.x B.ax v true) ∧ ∀ u, 2 ≤ u → G u = .none

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : ∃ rO, FOwned (ownOf G m) rO m
  kids : ∀ u r x ax w d, G u = .kid r x ax w d → KidA x ax w d r
  main : ∃ ph w r B, G 0 = .main ph w r B ∧ B.Ok ∧ MainA v B w ph r ∧ Shape v B G m ph
  t0 : m.threads[0]? = some { spawner := 0, joined := true }

/-- The protocol, in strict mode. -/
def proto : Proto Tgt Gh where
  inv := Inv v
  init tgt g := match tgt with
    | .writeWorker (x, w) => ∃ r ax, g = .kid r x ax w false
  fin g := ∃ r x ax w, g = .kid r x ax w true
  strict := true
  joins g := (∃ w r B, g = .main .taken w r B) ∨ ∃ r x ax w, g = .kid r x ax w false

/-- The declared result contract of `groupAsync`. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun r _ m _ => r = .ok v ∧ joinedAll 0 m

variable {v}

/-! ## Invariant bookkeeping -/

theorem inv_current {G : ThreadId → Gh} {m : Mem} (hi : Inv v G m) (t : ThreadId) :
    Inv v G { m with current := t } :=
  ⟨let ⟨rO, ho⟩ := hi.own; ⟨rO, ho.current t⟩, hi.kids, hi.main, hi.t0⟩

/-- A child that is not done was not joined: it is thread 1 in phase `async`. -/
theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r x ax w}
    (hi : Inv v G m) (hu : 0 < u) (hg : G u = .kid r x ax w false) :
    joinedB m u = false ∧ u < m.threads.size ∧ u = 1 := by
  obtain ⟨ph, w', hm, B, h0, -, -, hs⟩ := hi.main
  have hne : G u ≠ .none := fun he => by rw [hg] at he; cases he
  cases ph with
  | solo => exact absurd (hs.2.2 u hu) hne
  | async | taken =>
    obtain ⟨hsz, r1, -, -, hn⟩ := hs
    have : u = 1 := by
      by_cases h2 : 2 ≤ u
      · exact absurd (hn u h2) hne
      · unfold ThreadId at *; omega
    subst this
    refine ⟨?_, by rw [hsz]; decide, rfl⟩
    obtain ⟨gt, r1⟩ := r1
    unfold joinedB; rw [r1]; rfl
  | joined =>
    obtain ⟨hsz, r1, -, ⟨h', hk⟩, hn⟩ := hs
    by_cases h1 : u = 1
    · subst h1; rw [hg] at hk; cases hk
    · exact absurd (hn u (by unfold ThreadId at *; omega)) hne

theorem ownOf_upd {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} {g : Gh}
    (ht : m'.threads = m.threads) (hj : joinedB m u = false) :
    ownOf (upd G u g) m' = upd (ownOf G m) u g.res := by
  funext w
  unfold ownOf joinedB at *
  rw [ht]
  by_cases hw : w = u
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

/-- Every thread record has the spawner `main`. -/
theorem spawner0 {G : ThreadId → Gh} {m : Mem} (hi : Inv v G m) :
    ∀ r ∈ m.threads, r.spawner = 0 := by
  obtain ⟨ph, w, hm, B, -, -, -, hs⟩ := hi.main
  refine spawners_of_getElem fun i hi' => ?_
  have hk : ∀ (j : Nat) (jn : Bool) (gt : Bool),
      m.threads[j]? = some { spawner := 0, joined := jn, gated := gt } →
      ∀ (hj : j < m.threads.size), m.threads[j].spawner = 0 := by
    intro j jn gt he hj
    rw [Array.getElem?_eq_getElem hj] at he
    simp only [Option.some.injEq] at he
    rw [he]
  cases ph with
  | solo =>
    have : i = 0 := by have := hs.1; omega
    subst this; exact hk 0 true false hi.t0 _
  | async | taken =>
    obtain ⟨hsz, ⟨gt, r1⟩, -⟩ := hs
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hk 0 true false hi.t0 _
    · exact hk 1 false gt r1 _
  | joined =>
    obtain ⟨hsz, ⟨gt, r1⟩, -⟩ := hs
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hk 0 true false hi.t0 _
    · exact hk 1 true gt r1 _

/-! ## The child

What changes the protocol at the child's step is a lemma about the invariant; the walk is
`fsym`'s (`dispatch_spec`). -/

/-- A child that is not done is thread 1 and owns its flag, with `0`. -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {x : Ptr} {ax : Nat}
    {w : BitVec 32} (hi : (proto v).inv G m) (hu : 0 < u) (hgu : G u = .kid r x ax w false) :
    u = 1 ∧ 1 < m.threads.size ∧ ∃ rO b, FOwned (upd (ownOf G m) 1 r) rO { m with current := 1 } ∧
      x.block = some b ∧ x.off = 0 ∧ ax % 4 = 0 ∧ flagA x ax b 0 r := by
  have hi : Inv v G m := hi
  obtain ⟨hj, hut, rfl⟩ := kid_live hi hu hgu
  obtain ⟨b, hka⟩ := hi.kids 1 _ _ _ _ _ hgu
  obtain ⟨⟨hxb, hx0, hax⟩, hfl⟩ := sep_lift.mp hka
  obtain ⟨rO, ho⟩ := hi.own
  have hown : upd (ownOf G m) 1 r = ownOf G m := by
    rw [show r = ownOf G m 1 by unfold ownOf; rw [hj, hgu]; rfl, upd_same]
  exact ⟨rfl, hut, rO, b, by rw [hown]; exact ho.current 1, hxb, hx0, hax, hfl⟩

/-- The child's end: it owns its flag, now with its value. -/
theorem kid_done {G : ThreadId → Gh} {m m' : Mem} {r r' rO : Res} {x : Ptr} {ax : Nat}
    {w : BitVec 32} {b : BlockId} (hi : (proto v).inv G m) (hgu : G 1 = .kid r x ax w false)
    (ho : FOwned (upd (ownOf G m) 1 r') rO m') (hxb : x.block = some b) (hx0 : x.off = 0)
    (hax : ax % 4 = 0) (hq : flagA x ax b w r') (hth : m'.threads = m.threads)
    (hgr : m'.groups = m.groups) :
    (proto v).inv (upd G 1 (.kid r' x ax w true)) m' := by
  have hi : Inv v G m := hi
  have hj : joinedB m 1 = false := (kid_live hi (by decide) hgu).1
  refine ⟨⟨rO, ?_⟩, fun u' h' x' ax' w' d' hw => ?_, ?_, ?_⟩
  · rw [ownOf_upd hth hj]; exact ho
  · by_cases hwu : u' = 1
    · subst hwu; rw [upd_self] at hw; cases hw
      exact ⟨b, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hq⟩⟩
    · rw [upd_ne _ _ hwu] at hw; exact hi.kids u' _ _ _ _ _ hw
  · obtain ⟨ph, w₀, hm, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, w₀, hm, B, by rw [upd_ne _ _ (by decide)]; exact h0, hB, hma, ?_⟩
    have hnone : ∀ k, 1 < k → (∀ j, k ≤ j → G j = .none) →
        ∀ j, k ≤ j → upd G 1 (.kid r' x ax w true) j = .none := by
      intro k hk hn j hj
      rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn j hj
    have hrec : ∀ jn, KidRec m 1 jn → KidRec m' 1 jn := by
      intro jn hr; unfold KidRec at hr ⊢; rw [hth]; exact hr
    cases ph with
    | solo => exact absurd (hsh.2.2 1 (by decide)) (by rw [hgu]; exact fun h => by cases h)
    | async =>
      obtain ⟨hsz, r1, hgr', ⟨h', d', hk⟩, hn⟩ := hsh
      rw [hgu] at hk; cases hk
      exact ⟨by rw [hth]; exact hsz, hrec _ r1, by rw [hgr]; exact hgr',
        ⟨r', true, by rw [upd_self]⟩, hnone 2 (by decide) hn⟩
    | taken =>
      obtain ⟨hsz, r1, hgr', ⟨h', d', hk⟩, hn⟩ := hsh
      rw [hgu] at hk; cases hk
      exact ⟨by rw [hth]; exact hsz, hrec _ r1, by rw [hgr]; exact hgr',
        ⟨r', true, by rw [upd_self]⟩, hnone 2 (by decide) hn⟩
    | joined =>
      obtain ⟨-, -, -, ⟨h', hk⟩, -⟩ := hsh
      rw [hgu] at hk; cases hk
  · rw [hth]; exact hi.t0

/-- `main` spawned every thread, also after a step that keeps the threads. -/
theorem joined_of {G : ThreadId → Gh} {m m' : Mem} {u : ThreadId} (hi : (proto v).inv G m)
    (hth : m'.threads = m.threads) (hu : 0 < u) : joinedAll u m' :=
  joinedAll_of_main (fun r hr => spawner0 hi r (by rwa [hth] at hr)) hu

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (proto v).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (proto v).inv G m) :
    (proto v).WP u (dispatch tgt) ((proto v).QKid u) G { m with current := u } d := by
  cases tgt with
  | writeWorker a =>
    obtain ⟨x, w⟩ := a
    obtain ⟨r, ax, rfl⟩ := hg
    obtain ⟨rfl, hlt, rO, b, ho, hxb, hx0, hax, hfl⟩ := kid_facts hi hu hgu
    unfold dispatch
    fsym [writeWorker_spec w hxb hx0 hax, kid_done hi hgu, joined_of hi, Proto.QKid]

/-! ## `main`: the two outcomes of `Group.async` -/

/-- The caller fallback that the emitter renders for `writeWorker` (`Group.async`). -/
abbrev fallback : Ptr × BitVec 32 → ConcM Tgt Unit := fun a =>
  (do let (capture0, capture1) := a; discard (Zig.ConcM.liftMem (writeWorker capture0 capture1)) : Zig.ConcM Tgt Unit)

/-- The common post of both outcomes of `Group.async` (`main` resumed, every stop's invariant):
fallback leaves `main` in `solo` with `out = v`; assignment leaves the child in the group. -/
def AfterAsync (B : Blks) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ ph w r, (ph = .solo ∧ w = v ∨ ph = .async) ∧
    Inv v (upd G 0 (.main ph w r B)) m

/-- An assigned or a deferred task (`gt`): thread 1, recorded in the group, gets `out`. -/
theorem assign_after {B : Blks} (hB : B.Ok) {hX hGr : Res} (hdX : FHeap.Disjoint hX.heap hGr.heap)
    (hx : flagA B.x B.ax B.kx 0 hX) (hg : grpA B hGr) {G₁ : ThreadId → Gh} {m₁ m' : Mem}
    {child : ThreadId} {gt : Bool} (hi₁ : Inv v G₁ m₁)
    (hg₁ : G₁ 0 = .main .solo 0 (rsum hX hGr) B)
    (hf : ((Thread.forkWith gt).run { m₁ with current := 0 }).run = some (.ok (child, m'))) :
    AfterAsync (v := v) B (upd G₁ child (.kid hX B.x B.ax v false))
      { m' with scOff := m'.scOffIf true, groups := m'.groups.push (B.g, .task child) } := by
  obtain ⟨hxb, hgb, hx0, hg0, hax⟩ := hB
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi₁.main
  rw [hg₁] at h0; cases h0
  obtain ⟨hsz₁, hgr₁, hn₁⟩ := hsh
  obtain ⟨rfl, hth'⟩ := fork_threads hf
  obtain ⟨rO, ho₁⟩ := hi₁.own
  have hown₁ : ownOf G₁ m₁ 0 = rsum hGr hX := by
    simp only [ownOf, joinedB, hi₁.t0, hg₁, Gh.res]; exact rsum_comm hdX
  have ho' := FOwned.fork (ho₁.current 0) (by rw [hsz₁]; decide) hown₁ hdX.symm hf
  rw [hsz₁] at ho' ⊢
  have hjb' : joinedB m' = joinedB m₁ := joinedB_fork hf
  have hjb1 : joinedB m₁ 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m₁.threads.size ≤ 1 by omega)]
  have hfe := hf
  rw [Proto.forkWith_run] at hfe
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfe
  obtain ⟨-, hm'⟩ := hfe
  have hcur' : m'.current = 0 := by rw [← hm']
  have hgr' : m'.groups = m₁.groups := by rw [← hm']
  refine ⟨hcur', .async, 0, hGr, .inr rfl, ?_⟩
  refine ⟨⟨rO, ?_⟩, fun u h x ax w d hu => ?_, ⟨.async, 0, hGr, B, upd_self _ _ _,
    ⟨hxb, hgb, hx0, hg0, hax⟩, hg, ?_⟩, ?_⟩
  · have e : ownOf (upd (upd G₁ 1 (.kid hX B.x B.ax v false)) 0 (.main .async 0 hGr B))
        { m' with scOff := m'.scOffIf true, groups := m'.groups.push (B.g, .task 1) } =
        upd (upd (ownOf G₁ m₁) 0 hGr) 1 hX := by
      funext u
      unfold ownOf
      rw [show joinedB { m' with scOff := m'.scOffIf true, groups := m'.groups.push (B.g, .task 1) } = joinedB m' from rfl,
        hjb']
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res]
      · by_cases h1 : u = 1
        · subst h1; simp [hjb1, upd, Gh.res]
        · simp [upd, h0, h1]
    rw [e]; exact ho'.keep rfl rfl rfl rfl rfl
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h1 : u = 1
      · subst h1; rw [upd_self] at hu; cases hu
        exact ⟨B.kx, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hx⟩⟩
      · rw [upd_ne _ _ h1, hn₁ u (by unfold ThreadId at *; omega)] at hu; cases hu
  · refine ⟨by show m'.threads.size = 2; rw [hth']; simp [hsz₁], ?_, ?_,
      ⟨hX, false, by simp [upd]⟩, fun u hu => ?_⟩
    · refine ⟨gt, ?_⟩; show m'.threads[1]? = _
      rw [hth', Array.getElem?_push, if_pos hsz₁.symm]
    · show m'.groups.push (B.g, .task 1) = _
      rw [hgr', hgr₁]; rfl
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn₁ u (by unfold ThreadId at *; omega)]
  · show m'.threads[0]? = _
    rw [hth', Array.getElem?_push, if_neg (by omega)]; exact hi₁.t0

/-- The fallback's step: `main` wrote `v` to `out` itself and stays in `solo`. -/
theorem fallback_inv {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {r₀ rQ rO : Res}
    {bs : Array Byte} (hB : B.Ok) (hi : Inv v (upd G 0 (.main .solo 0 r₀ B)) m)
    (ho : FOwned (upd (ownOf (upd G 0 (.main .solo 0 r₀ B)) m) 0 rQ) rO m')
    (hbs : bs.size = 16)
    (hq : (up (bytesAt B.x B.ax 4 .stack (Enc.encode v)) ⋆ bauth B.kx 4 .stack Frac.one ⋆
      up (bytesAt B.g B.ag 16 .stack bs) ⋆ bauth B.kg 16 .stack Frac.one) rQ)
    (hth : m'.threads = m.threads) (hgr : m'.groups = m.groups) :
    Inv v (upd G 0 (.main .solo v rQ B)) m' := by
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hsz, hgr₀, hn⟩ := hsh
  have hj0 : joinedB m 0 = false := by simp [joinedB, hi.t0]
  obtain ⟨rX, rG, hd, rfl, hX, hG⟩ := sep_assoc' hq
  refine ⟨⟨rO, ?_⟩, fun u h x ax w d hu => ?_, ⟨.solo, v, rsum rX rG, B, upd_self _ _ _, hB,
    ⟨rX, rG, hd, rfl, hX, bs, sep_lift.mpr ⟨hbs, hG⟩⟩, ?_⟩, ?_⟩
  · have e := ownOf_upd (G := upd G 0 (.main .solo 0 r₀ B)) (g := .main .solo v (rsum rX rG) B)
      hth hj0
    rw [upd_upd] at e
    rw [e]; exact ho
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      have := hn u (by unfold ThreadId at *; omega)
      rw [upd_ne _ _ h0, hu] at this; cases this
  · refine ⟨by rw [hth]; exact hsz, by rw [hgr]; exact hgr₀, fun u hu => ?_⟩
    have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
    have := hn u hu
    rw [upd_ne _ _ hu0] at this ⊢; exact this
  · rw [hth]; exact hi.t0

/-- Nobody awaits the group before `Group.async`. -/
theorem solo_unawaited {G : ThreadId → Gh} {m : Mem} {w : BitVec 32} {r : Res} {B : Blks}
    (hi : Inv v G m) (hg : G 0 = .main .solo w r B) : m.groupAwaited B.g = false := by
  obtain ⟨ph, w', h, B', h0, -, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  simp [Mem.groupAwaited, hsh.2.1]

/-- **Both outcomes of `Group.async` establish `AfterAsync`.** Outcome 0 assigns thread 1 and
records it in the group; it gives `out` to the child. Outcome 1 runs `writeWorker(&out, v)` in
`main`, which keeps `out`. -/
theorem afterAsync_spec {σ : Type} {s : σ} (io : Io) (B : Blks) (hB : B.Ok) (c : Nat)
    (hc : c < groupAsyncOutcomes)
    (hX hGr : Res) (hdX : FHeap.Disjoint hX.heap hGr.heap) (hx : flagA B.x B.ax B.kx 0 hX)
    (hg : grpA B hGr) {G : ThreadId → Gh} {m : Mem} {n : Nat} (hcur : m.current = 0)
    (hi : Inv v (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) :
    (proto v).WP 0 ((groupAsyncOutcomeC c B.g io (Tgt.writeWorker (B.x, v))
      (fallback (B.x, v)) : CM Tgt σ Unit).run s)
      (fun r G' m' _ => r.2 = s ∧ AfterAsync (v := v) B G' m') G m n := by
  have hB' := hB
  obtain ⟨hxb, hgb, hx0, hg0, hax⟩ := hB
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hsz, hgr, hn⟩ := hsh
  unfold groupAsyncOutcomes at hc
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · -- Assignment: thread 1 gets `out`.
    simp only [groupAsyncOutcomeC]
    refine WP.groupAsyncC (io := io) fun k _ => ⟨.main .solo 0 (rsum hX hGr) B, hi,
      fun G₁ m₁ hg₁ hi₁ => ⟨.kid hX B.x B.ax v false, ⟨_, _, rfl⟩, solo_unawaited hi₁ hg₁,
        fun child m' hf => ?_⟩⟩
    exact ⟨rfl, assign_after hB' hdX hx hg hi₁ hg₁ hf⟩
  · -- Fallback: `main` runs the task with `out`, which it keeps.
    simp only [groupAsyncOutcomeC, if_neg (show (1 : Nat) ≠ 0 by decide)]
    refine WP.callC ?_
    show (proto v).WP 0 ((fun _ => ()) <$> ConcM.liftMem (writeWorker B.x v)) _ G m n
    obtain ⟨rO, ho⟩ := hi.own
    have hown : ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m 0 = rsum hX hGr := by
      simp [ownOf, joinedB, hi.t0, Gh.res]
    have ho' : FOwned (upd (ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) 0 (rsum hX hGr))
        rO m := by
      rw [(congrArg (upd (ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) 0) hown.symm).trans
        (upd_same _ 0)]
      exact ho
    have hP : (flagA B.x B.ax B.kx 0 ⋆ grpA B) (rsum hX hGr) := ⟨hX, hGr, hdX, rfl, hx, hg⟩
    have hth : 0 < m.threads.size := by rw [hsz]; decide
    clear ho hown
    fsym [writeWorker_spec v hxb hx0 hax, fallback_inv hB' hi]
  · -- Deferred: thread 1 is recorded in the group and starts only at `Group.await`.
    simp only [groupAsyncOutcomeC, if_neg (show (2 : Nat) ≠ 0 by decide),
      if_neg (show (2 : Nat) ≠ 1 by decide)]
    refine WP.groupDeferC (io := io) fun k _ => ⟨.main .solo 0 (rsum hX hGr) B, hi,
      fun G₁ m₁ hg₁ hi₁ => ⟨.kid hX B.x B.ax v false, ⟨_, _, rfl⟩, fun _ => .inr ⟨_, _, _, _, rfl⟩,
        solo_unawaited hi₁ hg₁, fun child m' hf => ?_⟩⟩
    exact ⟨rfl, assign_after hB' hdX hx hg hi₁ hg₁ hf⟩

/-! ## `main`: `Group.await` -/

/-- After `Group.await`: `main` owns `out = v` and the group, and no task is outstanding. -/
def Final (B : Blks) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ ph r, (ph = .solo ∨ ph = .joined) ∧ Inv v (upd G 0 (.main ph v r B)) m

/-- The invariant does not depend on `current`, and the parts not on the group table. -/
theorem inv_groups {G : ThreadId → Gh} {m : Mem} {so : Array ThreadId} {gs : Array (Ptr × GroupEntry)}
    (hi : Inv v G m)
    (hm : ∃ ph w r B, G 0 = .main ph w r B ∧ B.Ok ∧ MainA v B w ph r ∧
      Shape v B G { m with scOff := so, groups := gs } ph) :
    Inv v G { m with scOff := so, groups := gs } :=
  ⟨let ⟨rO, ho⟩ := hi.own; ⟨rO, ho.keep rfl rfl rfl rfl rfl⟩, hi.kids, hm, hi.t0⟩

/-- The take of the group without a task: it gets no awaiter. -/
theorem take_none {m : Mem} {g : Ptr} (hg : m.groups = #[]) :
    ((Thread.groupTake g).run m).run =
      some (.ok (#[], { m with scOff := m.scOffIf true, groups := #[] })) := by
  rw [Thread.groupTake_run (by simp [Mem.groupAwaited, hg])]
  simp [Mem.groupTasks, hg]

/-- The take of the one task: `main` is the group's awaiter. -/
theorem take_one {m : Mem} {g : Ptr} (hc : m.current = 0) (hg : m.groups = #[(g, .task 1)]) :
    ((Thread.groupTake g).run m).run =
      some (.ok (#[1], { m with scOff := m.scOffIf true, groups := #[(g, .awaiter 0)] })) := by
  rw [Thread.groupTake_run (by simp [Mem.groupAwaited, hg, GroupEntry.isAwaiter])]
  simp [Mem.groupTasks, hg, GroupEntry.task?, hc]

/-- **`Group.await` from either outcome.** After fallback the group is empty and nothing is
joined; after assignment `main` joins thread 1 and takes `out` back from it, with `v`. -/
theorem await_spec {σ : Type} {s : σ} (io : Io) (B : Blks) {G : ThreadId → Gh} {m : Mem}
    {n : Nat} (h : AfterAsync (v := v) B G m) :
    (proto v).WP 0 ((groupAwaitC B.g io : CM Tgt σ _).run s)
      (fun r G' m' _ => r = (.ok (), s) ∧ Final (v := v) B G' m') G m n := by
  obtain ⟨hc, ph, w, h, hph, hi⟩ := h
  obtain ⟨ph', w', h', B', h0, hB, hma, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  unfold groupAwaitC
  simp only [StateT.run_bind]
  -- the stop before the take: `main` keeps its phase
  refine WP.bind (WP.yieldC fun k _ => ⟨.main ph w h B, hi, fun G m₁ hg₁ hi₁ => ?_⟩)
  have hi : Inv v (upd G 0 (.main ph w h B)) { m₁ with current := 0 } := by
    rw [← hg₁, upd_same]; exact inv_current hi₁ 0
  clear hi₁ hg₁ hma hsh
  generalize hm : ({ m₁ with current := 0 } : Mem) = m at hi ⊢
  have hc : m.current = 0 := by rw [← hm]
  clear hm
  obtain ⟨ph', w', h', B', h0, hB, hma, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  rcases hph with ⟨rfl, hw⟩ | rfl
  · -- Fallback: the group is empty.
    subst w
    obtain ⟨hsz, hgr, hn⟩ := hsh
    have hrun := take_none hgr
    refine WP.bind (WP.callMC (fun e he => by rw [hrun] at he; cases he) fun tids m₁ hr => ?_)
    rw [hrun] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨rfl, ?_⟩
    -- `main` is not an `Io` task: no cancelation point (C05).
    refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
    rw [isTask_run] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨hb, rfl⟩ := hr
    obtain rfl : b = false := by rw [← hb]; simp [hc]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind]
    rw [← Array.forIn_toList]
    simp only [List.forIn_nil, StateT.run_pure, pure_bind]
    refine WP.bind (WP.callMC (fun e he => by rw [Thread.groupDone_run] at he; cases he)
      fun _ m₉ hr => ?_)
    rw [Thread.groupDone_run] at hr; cases hr
    exact ⟨rfl, WP.pure' ⟨rfl, hc, .solo, h, .inl rfl, inv_groups hi ⟨.solo, v, h, B, upd_self _ _ _,
      hB, hma, hsz, by simp, hn⟩⟩⟩
  · -- Assignment: take thread 1 from the group and join it.
    obtain ⟨hsz, r1, hgr, hk1, hn⟩ := hsh
    have hrun := take_one hc hgr
    refine WP.bind (WP.callMC (fun e he => by rw [hrun] at he; cases he) fun tids m₁ hr => ?_)
    rw [hrun] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨rfl, ?_⟩
    -- `main` is not an `Io` task: no cancelation point (C05).
    refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
    rw [isTask_run] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨hb, rfl⟩ := hr
    obtain rfl : b = false := by rw [← hb]; simp [hc]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hiT : Inv v (upd G 0 (.main .taken w h B)) { m with
        scOff := m.scOffIf true, groups := #[(B.g, .awaiter 0)] } := by
      have hi' := hi
      obtain ⟨⟨rO, own⟩, kids, -, t0⟩ := hi'
      refine ⟨⟨rO, ?_⟩, fun u h₀ x ax w₀ d hu => ?_, ⟨.taken, w, h, B, upd_self _ _ _, hB, hma,
        hsz, r1, rfl, ?_, ?_⟩, t0⟩
      · have e : ownOf (upd G 0 (.main .taken w h B))
            { m with scOff := m.scOffIf true, groups := #[(B.g, .awaiter 0)] } =
            ownOf (upd G 0 (.main .async w h B)) m := by
          funext u; unfold ownOf
          by_cases h0 : u = 0
          · subst h0; simp [joinedB, upd, Gh.res]
          · simp only [show joinedB { m with
              scOff := m.scOffIf true, groups := #[(B.g, .awaiter 0)] } = joinedB m from rfl, upd, h0,
              ↓reduceIte]
        rw [e]; exact own.keep rfl rfl rfl rfl rfl
      · by_cases h0 : u = 0
        · subst h0; rw [upd_self] at hu; cases hu
        · rw [upd_ne _ _ h0] at hu
          exact kids u h₀ x ax w₀ d (by rw [upd_ne _ _ h0]; exact hu)
      · obtain ⟨hk, d, e⟩ := hk1
        exact ⟨hk, d, by rw [upd_ne _ _ (by decide)] at e ⊢; exact e⟩
      · intro u hu
        have := hn u hu
        rw [upd_ne _ _ (by unfold ThreadId at *; omega)] at this ⊢; exact this
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, bind_assoc]
    refine WP.bind (WP.joinC fun k _ => ⟨.main .taken w h B, hiT, fun G₁ m₁ hg₁ hi₁ => ?_⟩)
    obtain ⟨ph, w₁, hm, B', h0, -, hma₁, hsh⟩ := hi₁.main
    rw [hg₁] at h0; cases h0
    obtain ⟨hsz₁, ⟨gt₁, r1₁⟩, hgr₁, ⟨hk, dk, hk1₁⟩, hn₁⟩ := hsh
    refine ⟨fun _ => ⟨by exact Nat.zero_lt_succ _, by rw [hsz₁]; decide, .inl ⟨_, _, _, rfl⟩, by
      have hr := r1₁
      simp [Thread.joinValid, Mem.isGated, hr, hgr₁]⟩,
      fun hfin => ⟨fun _ => join_run r1₁ rfl rfl (.inr (by simp [hgr₁])), fun m₂ hj => ?_⟩⟩
    obtain ⟨hk', x', ax', w', hf1⟩ := hfin
    rw [hf1] at hk1₁; cases hk1₁
    obtain ⟨bo, hka1⟩ := hi₁.kids 1 _ _ _ _ _ hf1
    obtain ⟨⟨hbo, -, -⟩, hka1⟩ := sep_lift.mp hka1
    rw [hB.1] at hbo; cases hbo
    simp only [↓reduceIte] at hka1
    obtain ⟨hc₂, hth₂⟩ := join_threads r1₁ hj
    obtain ⟨rO₁, ho₁⟩ := hi₁.own
    have e0 : ownOf G₁ m₁ 0 = h := by simp [ownOf, joinedB, hg₁, hi₁.t0, Gh.res]
    have e1 : ownOf G₁ m₁ 1 = hk := by
      have r : m₁.threads[1]? = some { spawner := 0, joined := false, gated := gt₁ } := r1₁
      simp [ownOf, joinedB, r, hf1, Gh.res]
    -- the child's part is its flag, without read shares: the join gathers none
    have ho₂ := FOwned.join (ho₁.current 0) (by rw [hsz₁]; decide) (by decide) hj
      (.none fun l => .inr (by rw [e1]; exact flagA_unshared _ _ _ _ hk hka1 l))
    have hd01 : FHeap.Disjoint h.heap hk.heap := by
      have := ho₁.disj (u := 0) (v := 1) (by rw [hsz₁]; decide) (by rw [hsz₁]; decide) (by decide)
      rwa [e0, e1] at this
    rw [e0, e1] at ho₂
    have hjb₂ : ∀ u, joinedB m₂ u = if u = 1 then true else joinedB m₁ u := by
      intro u
      unfold joinedB
      rw [hth₂]
      by_cases h1 : u = 1
      · subst h1
        rw [Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁]; decide)]; rfl
      · rw [Array.getElem?_setIfInBounds_ne (Ne.symm h1)]; simp [h1]
    have hgr₂ : m₂.groups = m₁.groups := by
      obtain ⟨rec, -, -, hm₂⟩ := Proto.join_eq hj
      rw [hm₂]
    simp only [StateT.run_pure, pure_bind]
    -- the end of the await: the group has no awaiter
    refine WP.bind (WP.callMC (fun e he => by rw [Thread.groupDone_run] at he; cases he)
      fun _ m₃ hr => ?_)
    rw [Thread.groupDone_run, hgr₂, hgr₁, hc₂,
      show #[(B.g, GroupEntry.awaiter 0)].filter (· != (B.g, .awaiter 0)) = #[] by simp] at hr
    cases hr
    refine ⟨rfl, WP.pure' ⟨rfl, hc₂, .joined, rsum h hk, .inr rfl, ⟨rO₁, ?_⟩,
      fun u h₀ x ax w₀ d hu => ?_, ⟨.joined, v, rsum h hk, B, upd_self _ _ _, hB, ?_, ?_⟩, ?_⟩⟩
    · have e : ownOf (upd G₁ 0 (.main .joined v (rsum h hk) B)) { m₂ with groups := #[] } =
          upd (upd (ownOf G₁ m₁) 1 rnil) 0 (rsum h hk) := by
        funext u
        unfold ownOf
        rw [show joinedB { m₂ with groups := #[] } = joinedB m₂ from rfl, hjb₂]
        by_cases h0 : u = 0
        · subst h0; simp [joinedB, hi₁.t0, upd, Gh.res]
        · by_cases h1 : u = 1
          · subst h1; simp [upd]
          · simp [upd, h0, h1]
      rw [e]; exact ho₂.keep rfl rfl rfl rfl rfl
    · by_cases h0 : u = 0
      · subst h0; rw [upd_self] at hu; cases hu
      · rw [upd_ne _ _ h0] at hu; exact hi₁.kids u _ _ _ _ _ hu
    · exact ⟨hk, h, hd01.symm, rsum_comm hd01, hka1, hma₁⟩
    · refine ⟨by rw [hth₂, Array.size_setIfInBounds, hsz₁], ?_, rfl,
        ⟨hk, by rw [upd_ne _ _ (by decide)]; exact hf1⟩, fun u hu => ?_⟩
      · refine ⟨gt₁, ?_⟩; rw [hth₂, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁]; decide)]
      · rw [upd_ne _ _ (by unfold ThreadId at *; omega), hn₁ u hu]
    · rw [hth₂, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi₁.t0

/-- After `Group.await`, every thread that `main` spawned is joined. -/
theorem final_joined {G : ThreadId → Gh} {m : Mem} {ph : Ph} {w : BitVec 32} {r : Res}
    {B : Blks} (hph : ph = .solo ∨ ph = .joined) (hi : Inv v (upd G 0 (.main ph w r B)) m) :
    joinedAll 0 m := by
  obtain ⟨ph', w', h', B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  intro r hr _
  obtain ⟨i, hil, rfl⟩ := Array.mem_iff_getElem.mp hr
  have hget : m.threads[i]? = some m.threads[i] := Array.getElem?_eq_getElem hil
  rcases hph with rfl | rfl
  · have : i = 0 := by have := hsh.1; omega
    subst this; rw [Option.some.inj (hget.symm.trans hi.t0)]
  · obtain ⟨hsz, ⟨gt, r1⟩, -⟩ := hsh
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Option.some.inj (hget.symm.trans hi.t0)]
    · rw [Option.some.inj (hget.symm.trans r1)]

/-! ## `main` -/

/-- **The protocol's step at `Group.async`**, from the two fresh blocks of `main` (`out = 0`,
the group at `.init`): every resource outcome reaches `AfterAsync` (`afterAsync_spec`). -/
theorem wp_async {σ : Type} {s : σ} {io : Io} {x g : Ptr} {kx kg : BlockId} {ax ag : Nat}
    {r : Res} {m : Mem} {n : Nat} {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m) (hc : m.current = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hgr : m.groups = #[])
    (hxb : x.block = some kx) (hx0 : x.off = 0) (hgb : g.block = some kg) (hg0 : g.off = 0)
    (hax : ax % 4 = 0)
    (hA : ((up (bytesAt g ag 16 .stack
        (writeBytes (Array.replicate 16 Byte.undef) 0 (Enc.encode IoGroup.init))) ⋆
        bext kg 16 .stack) ⋆
      up (bytesAt x ax 4 .stack (writeBytes (Array.replicate 4 Byte.undef) 0
        (Enc.encode (0 : BitVec 32)))) ⋆ bauth kx 4 .stack Frac.one) r)
    (hk : ∀ G₁ m' n', AfterAsync (v := v) ⟨x, g, kx, kg, ax, ag⟩ G₁ m' → Q ((), s) G₁ m' n') :
    (proto v).WP 0 ((groupAsyncWithPolicyC .fallible g io (Tgt.writeWorker (x, v))
      ((fun _ => ()) <$> ConcM.liftMem (writeWorker x v)) : CM Tgt σ Unit).run s) Q
      (fun _ => .none) m n := by
  rw [writeBytes_all (by rw [Array.size_replicate]; exact enc_group),
    writeBytes_all (by simp [LawfulEnc.size_encode_u32])] at hA
  obtain ⟨hGr, hX, hd, rfl, hgF, hxF⟩ := hA
  let B : Blks := ⟨x, g, kx, kg, ax, ag⟩
  have hB : B.Ok := ⟨hxb, hgb, hx0, hg0, hax⟩
  have hgA : grpA B hGr := ⟨_, sep_lift.mpr ⟨enc_group, hgF⟩⟩
  have hdX := FHeap.Disjoint.symm hd
  replace ho : FOwned (upd (fun _ => rnil) 0 (rsum hX hGr)) rnil m := by
    rw [← rsum_comm hd]; exact ho
  have hi₀ : Inv v (upd (fun _ => .none) 0 (.main .solo 0 (rsum hX hGr) B)) m := by
    refine ⟨⟨rnil, ?_⟩, fun u h x ax w dn hu => ?_, ⟨.solo, 0, rsum hX hGr, B, upd_self _ _ _, hB,
      ⟨hX, hGr, hdX, rfl, hxF, hgA⟩, by rw [hth]; rfl, hgr, fun u hu => ?_⟩, by rw [hth]; rfl⟩
    · have e : ownOf (upd (fun _ => .none) 0 (.main .solo 0 (rsum hX hGr) B)) m =
          upd (fun _ => rnil) 0 (rsum hX hGr) := by
        funext u
        by_cases hu : u = 0
        · subst hu; simp [ownOf, joinedB, hth, upd, Gh.res]
        · simp only [ownOf, upd, hu, ↓reduceIte, Gh.res]; split <;> rfl
      rw [e]; exact ho
    · by_cases h0 : u = 0
      · subst h0; rw [upd_self] at hu; cases hu
      · rw [upd_ne _ _ h0] at hu; cases hu
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]
  refine WP.groupAsyncWithPolicyC fun k _ => ⟨.main .solo 0 (rsum hX hGr) B, hi₀,
    fun G₁ m₅ hg₁ hi₅ c hc => WP.mono ?_ (afterAsync_spec (v := v) io B hB c hc hX hGr hdX hxF
      hgA rfl (by rw [← hg₁, upd_same]; exact inv_current hi₅ 0))⟩
  rintro ⟨⟨⟩, s'⟩ G₂ m₆ d₂ ⟨hs', hA₆⟩
  simp only at hs'
  subst hs'
  exact hk _ _ _ hA₆

/-- **The protocol's step at `Group.await`**: from either outcome, `main` owns `out = v` and the
group, and every thread it spawned is joined (`await_spec`, `final_joined`). -/
theorem wp_await {σ : Type} {s : σ} {io : Io} {x g : Ptr} {kx kg : BlockId} {ax ag : Nat}
    {G : ThreadId → Gh} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : AfterAsync (v := v) ⟨x, g, kx, kg, ax, ag⟩ G m)
    (hk : ∀ G₁ m' n' (own : ThreadId → Res) rO rM bs, m'.current = 0 →
      FOwned (upd own 0 rM) rO m' → 0 < m'.threads.size → bs.size = 16 →
      (flagA x ax kx v ⋆ (up (bytesAt g ag 16 .stack bs) ⋆ bext kg 16 .stack)) rM →
      joinedAll 0 m' → Q (.ok (), s) G₁ m' n') :
    (proto v).WP 0 ((groupAwaitC g io : CM Tgt σ _).run s) Q G m n := by
  refine WP.mono ?_ (await_spec io ⟨x, g, kx, kg, ax, ag⟩ h)
  rintro r G₃ m₇ d₃ ⟨rfl, hc₇, ph, rM, hph, hi₇⟩
  obtain ⟨ph', w', h', B', h0, -, hma, -⟩ := hi₇.main
  rw [upd_self] at h0; cases h0
  have hM : (flagA x ax kx v ⋆ grpA ⟨x, g, kx, kg, ax, ag⟩) rM := by
    rcases hph with rfl | rfl <;> exact hma
  obtain ⟨hX₇, hG₇, hd₇, rfl, hx₇, bs, hg₇⟩ := hM
  obtain ⟨hbs, hg₇⟩ := sep_lift.mp hg₇
  obtain ⟨rO₇, ho₇⟩ := hi₇.own
  refine hk _ _ _ (ownOf (upd G₃ 0 (.main ph v (rsum hX₇ hG₇) ⟨x, g, kx, kg, ax, ag⟩)) m₇) rO₇ _
    bs hc₇ ?_
    (Array.getElem?_eq_some_iff.mp hi₇.t0).1 hbs ⟨hX₇, hG₇, hd₇, rfl, hx₇, hg₇⟩
    (final_joined hph hi₇)
  have hown : ownOf (upd G₃ 0 (.main ph v (rsum hX₇ hG₇) ⟨x, g, kx, kg, ax, ag⟩)) m₇ 0 =
      rsum hX₇ hG₇ := by
    simp [ownOf, joinedB, hi₇.t0, Gh.res]
  rw [(congrArg (upd _ 0) hown.symm).trans (upd_same _ 0)]
  exact ho₇

theorem main_spec (σ : Placement) (io : Io) (lim : Option Nat) (d : Nat) :
    (proto v).WP 0 (groupAsync io v) (QM v) (fun _ => .none)
      { ({ mem0 σ with spawnLimit := lim } : Mem) with current := 0 } d := by
  unfold groupAsync
  obtain ⟨ho, hpl, hth, hat, hq, hb, hgr⟩ := start_facts σ lim
  fsym [FTriple.allocStackDrop 16 8, enc_group, wp_async, wp_await, flagA_load,
    joinedAll_of_threads]

/-! ## The results -/

/-- **`groupAsync io v` returns `.ok v` under every schedule, every resource outcome, every
initial budget and every placement**, and joins every thread it spawned. Assigned and fallback
executions both reach this declared contract (`afterAsync_spec`). -/
theorem groupAsync_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {lim : Option Nat} {fuel : Nat} {o : Nat → Nat}
    {r : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (groupAsync io v) { mem0 σ with spawnLimit := lim }).run =
      some (.ok (r, m))) :
    r = .ok v ∧ joinedAll 0 m := by
  obtain ⟨_, _, hq⟩ := (proto v).run_sound env (Proto.of_available henv) dispatch (fun _ => .none) dispatch_spec
    (fun _ _ _ _ _ hq => hq.2) rfl (main_spec σ io lim) h
  exact hq

/-- **No run of `groupAsync io v` gives an error**, for every schedule, resource outcome and
budget: no race on `out` between the child and `main`, no invalid join, no use after free. -/
theorem groupAsync_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {lim : Option Nat} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (groupAsync io v) { mem0 σ with spawnLimit := lim }).run ≠
      some (.error e) :=
  (proto v).run_safe env (Proto.of_available henv) dispatch (fun _ => .none) rfl dispatch_spec (fun _ _ _ _ hq => hq.2) rfl
    (main_spec σ io lim)

end SpawnFailure.Group
