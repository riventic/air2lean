import SpawnFailure.Gen
import ZigLean.Sep.Thread.ThreadSpawn
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Thread.Group
import ZigLean.Sep.Sync.LockWord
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
moves to the child at the spawn (`FOwned.fork`) and back at the join (`FOwned.join`). While the group
has a task, `main` lends its block to the protocol's rest (`FOwned.lendGroup`,
`FOwned.returnGroup`), and the group's operations and the child record accesses to it
(`FOwned.records`, `kid_records`) and store its token there (`FOwned.setGroup`).

`main` and the child are each one `fsym` walk. The protocol's steps are rules about the
invariant, passed as hints: `wp_async` (both outcomes, from `afterAsync_spec`) and `wp_await`
(from `await_spec`) at `main`'s stops; `writeWorker_spec` and `kid_done` in the child. The
fallback's own write is a walk too (`fallback_inv`). -/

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
  B.x.block = some B.kx ∧ B.g.block = some B.kg ∧ B.x.off = 0 ∧ B.g.off = 0 ∧ B.ax % 4 = 0 ∧
    B.ag % 8 = 0

/-- The `Io.Group`'s block, with the group's token `t`. -/
def grpA (B : Blks) (t : Option ThreadId) : FAssn :=
  up (bytesAt B.g B.ag 16 .stack (groupBytes t)) ⋆ bext B.kg 16 .stack

theorem grpA_res {B : Blks} {t : Option ThreadId} (hB : B.Ok) {r : Res} (h : grpA B t r) :
    GroupRes B.g t r := by
  obtain ⟨-, -, -, hg0, -, hag⟩ := hB
  exact .of_block h (by rw [hg0]; simpa using hag) nofun

/-! ## Protocol -/

/-- Where `main` is: no task was assigned (`solo`, `out = w`), the task is thread 1 in the
group (`async`), `Group.await` took thread 1 from the group and waits for it, with its handle
consumed (`taken`), or joined it (`joined`). -/
inductive Ph where
  | solo | async | taken | joined
  deriving DecidableEq

inductive Gh where
  | none
  /-- `main` at `ph` with `r`: its own, or the lent group (`Gh.lent`); `w` is `out` in `solo`. -/
  | main (ph : Ph) (w : BitVec 32) (r : Res) (B : Blks)
  /-- A child of the group at `g`: it owns `r`, the `u32` at `x` (address `ax`); `done`: it wrote
  `v`. -/
  | kid (r : Res) (g x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool)

/-- The group has a task. -/
def Ph.busy : Ph → Bool
  | .async | .taken => true
  | _ => false

/-- The resource that a thread owns. -/
def Gh.res : Gh → Res
  | .main ph _ r _ => if ph.busy then rnil else r
  | .kid r _ _ _ _ _ => r
  | .none => rnil

/-- The resource that a thread lends to the protocol's rest: the block of a group with a task. -/
def Gh.lent : Gh → Res
  | .main ph _ r _ => if ph.busy then r else rnil
  | _ => rnil

/-- The protocol's rest: what `main` lends. -/
def rest (G : ThreadId → Gh) : Res := (G 0).lent

/-- A child's part: its `u32` block, with `v` when it is done. -/
def KidA (x : Ptr) (ax : Nat) (v : BitVec 32) (done : Bool) : FAssn :=
  FAssn.ex fun b : BlockId => ⟪x.block = some b ∧ x.off = 0 ∧ ax % 4 = 0⟫ ⋆
    flagA x ax b (if done then v else 0)

variable (v : BitVec 32)

/-- `main`'s resource at each phase. -/
def MainA (B : Blks) (w : BitVec 32) : Ph → FAssn
  | .solo => flagA B.x B.ax B.kx w ⋆ grpA B none
  | .async | .taken => grpA B (some 1)
  | .joined => flagA B.x B.ax B.kx v ⋆ grpA B none

/-- The thread record of child `u` (an assigned or a deferred task, `gated`). -/
def KidRec (m : Mem) (u : ThreadId) (joined : Bool) (joiner : Option ThreadId) : Prop :=
  ∃ gt, m.threads[u]? = some { spawner := 0, joined, gated := gt, joiner }

/-- The threads and the group at each phase of `main`. -/
def Shape (B : Blks) (G : ThreadId → Gh) (m : Mem) : Ph → Prop
  | .solo => m.threads.size = 1 ∧ m.groups = #[] ∧ ∀ u, 1 ≤ u → G u = .none
  | .async => m.threads.size = 2 ∧ KidRec m 1 false none ∧ m.groups = #[(B.g, .task 1)] ∧
      (∃ r d, G 1 = .kid r B.g B.x B.ax v d) ∧ ∀ u, 2 ≤ u → G u = .none
  | .taken => m.threads.size = 2 ∧ KidRec m 1 false (some 0) ∧ m.groups = #[(B.g, .awaiter 0)] ∧
      (∃ r d, G 1 = .kid r B.g B.x B.ax v d) ∧ ∀ u, 2 ≤ u → G u = .none
  | .joined => m.threads.size = 2 ∧ KidRec m 1 true (some 0) ∧ m.groups = #[] ∧
      (∃ r, G 1 = .kid r B.g B.x B.ax v true) ∧ ∀ u, 2 ≤ u → G u = .none

/-- The parts of the threads: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : FOwned (ownOf G m) (rest G) m
  kids : ∀ u r g x ax w d, G u = .kid r g x ax w d → KidA x ax w d r
  main : ∃ ph w r B, G 0 = .main ph w r B ∧ B.Ok ∧ MainA v B w ph r ∧ Shape v B G m ph
  t0 : m.threads[0]? = some { spawner := 0, joined := true }
  /-- `main` may use the group, whose task is thread 1. -/
  grp : ∀ ph w r B, G 0 = .main ph w r B → ph.busy = true → GroupCell B.g 0 [1] m

/-- The protocol, in strict mode. -/
def proto : Proto Tgt Gh where
  inv := Inv v
  init tgt g := match tgt with
    | .writeWorker _ => False
    | .writeWorker_task gr (x, w) => ∃ r ax, g = .kid r gr x ax w false
  fin g := ∃ r gr x ax w, g = .kid r gr x ax w true
  strict := true
  joins g := (∃ w r B, g = .main .taken w r B) ∨ ∃ r gr x ax w, g = .kid r gr x ax w false

instance : (proto v).ErrnoStable := .of_fowned fun _ _ _ _ _ hi ho =>
  ⟨ho _ _ hi.own, hi.kids, hi.main, hi.t0,
    fun ph w r B h0 hb => (hi.grp ph w r B h0 hb).congr rfl rfl⟩

/-- The declared result contract of `groupAsync`. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun r _ m _ => r = .ok v ∧ allConsumed m

variable {v}

/-! ## Invariant bookkeeping -/

theorem inv_current {G : ThreadId → Gh} {m : Mem} (hi : Inv v G m) (t : ThreadId) :
    Inv v G { m with current := t } :=
  ⟨hi.own.current t, hi.kids, hi.main, hi.t0, fun ph w r B h0 hp =>
    (hi.grp ph w r B h0 hp).congr rfl rfl⟩

/-- A child that is not done was not joined: it is thread 1 in phase `async`. -/
theorem kid_live {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r g x ax w}
    (hi : Inv v G m) (hu : 0 < u) (hg : G u = .kid r g x ax w false) :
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

/-! ## The child

What changes the protocol at the child's step is a lemma about the invariant; the walk is
`fsym`'s (`dispatch_spec`). -/

/-- A child that is not done is thread 1 and owns its flag, with `0`. -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {g x : Ptr} {ax : Nat}
    {w : BitVec 32} (hi : (proto v).inv G m) (hu : 0 < u) (hgu : G u = .kid r g x ax w false) :
    u = 1 ∧ 1 < m.threads.size ∧ ∃ b, FOwned (upd (ownOf G m) 1 r) (rest G) m ∧
      x.block = some b ∧ x.off = 0 ∧ ax % 4 = 0 ∧ flagA x ax b 0 r := by
  have hi : Inv v G m := hi
  obtain ⟨hj, hut, rfl⟩ := kid_live hi hu hgu
  obtain ⟨b, hka⟩ := hi.kids 1 _ _ _ _ _ _ hgu
  obtain ⟨⟨hxb, hx0, hax⟩, hfl⟩ := sep_lift.mp hka
  have hown : upd (ownOf G m) 1 r = ownOf G m := by
    rw [show r = ownOf G m 1 by unfold ownOf; rw [hj, hgu]; rfl, upd_same]
  exact ⟨rfl, hut, b, by rw [hown]; exact hi.own, hxb, hx0, hax, hfl⟩

/-- The child's end: it owns its flag, now with its value. -/
theorem kid_done {G : ThreadId → Gh} {m m' : Mem} {r r' : Res} {g x : Ptr} {ax : Nat}
    {w : BitVec 32} {b : BlockId} {hF : Heap} (hi : (proto v).inv G m) (hgu : G 1 = .kid r g x ax w false)
    (ho : FOwned (upd (ownOf G m) 1 r') (rest G) m') (hxb : x.block = some b) (hx0 : x.off = 0)
    (hax : ax % 4 = 0) (hq : flagA x ax b w r')
    (hs : FStepIn ((rest G).heap.erase ∪ hF) m m') :
    (proto v).inv (upd G 1 (.kid r' g x ax w true)) m' := by
  have hi : Inv v G m := hi
  have hj : joinedB m 1 = false := (kid_live hi (by decide) hgu).1
  have hth : m'.threads = m.threads := hs.threads
  have hgr : m'.groups = m.groups := hs.groups
  refine ⟨?_, fun u' h' g' x' ax' w' d' hw => ?_, ?_, ?_, fun ph w₀ rG B h0 hp => ?_⟩
  · rw [ownOf_upd hth hj]; exact ho
  · by_cases hwu : u' = 1
    · subst hwu; rw [upd_self] at hw; cases hw
      exact ⟨b, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hq⟩⟩
    · rw [upd_ne _ _ hwu] at hw; exact hi.kids u' _ _ _ _ _ _ hw
  · obtain ⟨ph, w₀, hm, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, w₀, hm, B, by rw [upd_ne _ _ (by decide)]; exact h0, hB, hma, ?_⟩
    have hnone : ∀ k, 1 < k → (∀ j, k ≤ j → G j = .none) →
        ∀ j, k ≤ j → upd G 1 (.kid r' g x ax w true) j = .none := by
      intro k hk hn j hj
      rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn j hj
    have hrec : ∀ jn jr, KidRec m 1 jn jr → KidRec m' 1 jn jr := by
      intro jn jr hr; unfold KidRec at hr ⊢; rw [hth]; exact hr
    cases ph with
    | solo => exact absurd (hsh.2.2 1 (by decide)) (by rw [hgu]; exact fun h => by cases h)
    | async =>
      obtain ⟨hsz, r1, hgr', ⟨h', d', hk⟩, hn⟩ := hsh
      rw [hgu] at hk; cases hk
      exact ⟨by rw [hth]; exact hsz, hrec _ _ r1, by rw [hgr]; exact hgr',
        ⟨r', true, by rw [upd_self]⟩, hnone 2 (by decide) hn⟩
    | taken =>
      obtain ⟨hsz, r1, hgr', ⟨h', d', hk⟩, hn⟩ := hsh
      rw [hgu] at hk; cases hk
      exact ⟨by rw [hth]; exact hsz, hrec _ _ r1, by rw [hgr]; exact hgr',
        ⟨r', true, by rw [upd_self]⟩, hnone 2 (by decide) hn⟩
    | joined =>
      obtain ⟨-, -, -, ⟨h', hk⟩, -⟩ := hsh
      rw [hgu] at hk; cases hk
  · rw [hth]; exact hi.t0
  · -- the group's block is lent, so the child's step does not touch it
    rw [upd_ne _ _ (by decide)] at h0
    refine (hi.grp ph w₀ rG B h0 hp).step hs fun l hl => ?_
    obtain ⟨ph', w', hm, B', h0', hB, hma, -⟩ := hi.main
    rw [h0] at h0'; cases h0'
    have hG : GroupRes B.g (some 1) rG := grpA_res hB (by cases ph <;> first | exact hma | cases hp)
    simp [rest, h0, Gh.lent, hp, FHeap.erase, hG.cell l hl]

/-- The child's group is in the protocol's rest, with the child as its token: `main` lent it, and
did not join the child. -/
theorem kid_group {G : ThreadId → Gh} {m : Mem} {r : Res} {g x : Ptr} {ax : Nat} {w : BitVec 32}
    {d : Bool} (hi : Inv v G m) (hj : joinedB m 1 = false) (hgu : G 1 = .kid r g x ax w d) :
    GroupRes g (some 1) (rest G) ∧ GroupCell g 0 [1] m := by
  obtain ⟨ph, w₀, rG, B, h0, hB, hma, hsh⟩ := hi.main
  have hrest : ph.busy = true → rest G = rG := fun hp => by simp [rest, h0, Gh.lent, hp]
  cases ph with
  | solo => exact absurd (hsh.2.2 1 (by decide)) (by rw [hgu]; exact fun h => by cases h)
  | async | taken =>
    obtain ⟨-, -, -, ⟨_, _, hk⟩, -⟩ := hsh
    rw [hgu] at hk; cases hk
    exact ⟨hrest rfl ▸ grpA_res hB hma, hi.grp _ _ _ _ h0 rfl⟩
  | joined =>
    obtain ⟨-, ⟨gt, r1⟩, -⟩ := hsh
    simp [joinedB, r1] at hj

/-- The child's accesses to its group (`hr`) keep the invariant: `main` lent the bytes. -/
theorem kid_records {G : ThreadId → Gh} {m m' : Mem} {r : Res} {g x : Ptr} {ax : Nat}
    {w : BitVec 32} {d : Bool} (hi : Inv v G m) (hj : joinedB m 1 = false)
    (hgu : G 1 = .kid r g x ax w d) (hr : m.Records (GroupAt g) m') (hc : GroupCell g 0 [1] m') :
    Inv v G m' := by
  have hG := (kid_group hi hj hgu).1
  have hown : ownOf G m' = ownOf G m := by
    funext u; simp only [ownOf, LockWord.joinedB_congr hr.threads]
  refine ⟨hown ▸ hi.own.records hr hG.cell, hi.kids, ?_, by rw [hr.threads]; exact hi.t0,
    fun ph w₀ rG B h0 hp => ?_⟩
  · obtain ⟨ph, w₀, rG, B, h0, hB, hma, hsh⟩ := hi.main
    refine ⟨ph, w₀, rG, B, h0, hB, hma, ?_⟩
    cases ph <;> simpa only [Shape, KidRec, hr.threads, hr.groups] using hsh
  · obtain ⟨ph', w', rG', B', h0', -, -, hsh⟩ := hi.main
    rw [h0] at h0'; cases h0'
    cases ph with
    | solo | joined => cases hp
    | async | taken =>
      obtain ⟨-, -, -, ⟨_, _, hk⟩, -⟩ := hsh
      rw [hgu] at hk; cases hk; exact hc

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (proto v).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : (proto v).inv G m) :
    (proto v).WP u (dispatch tgt) ((proto v).QKid u) G { m with current := u } d := by
  cases tgt with
  | writeWorker _ => exact hg.elim
  | writeWorker_task gr a =>
    obtain ⟨x, w⟩ := a
    obtain ⟨r, ax, rfl⟩ := hg
    obtain ⟨hj, -, rfl⟩ := kid_live hi hu hgu
    have hi : Inv v G { m with current := 1 } := inv_current hi 1
    have hb := fun {G' : ThreadId → Gh} {m' : Mem} {r' : Res} {d' : Bool} (hi' : Inv v G' m')
        (hj' : joinedB m' 1 = false) (hg' : G' 1 = .kid r' gr x ax w d') =>
      have ⟨hG, hc⟩ := kid_group hi' hj' hg'
      (⟨hi'.own.groupBlk hG fun _ _ => rfl, hc⟩ : GroupBlk gr (some 1) m' ∧ GroupCell gr 0 [1] m')
    unfold dispatch
    -- the child's accesses to the group, around its write
    refine WP.groupTask (List.mem_singleton.mpr rfl) (hb hi hj hgu).1 (hb hi hj hgu).2
      fun m₁ hr hc => ?_
    have hi₁ : (proto v).inv G m₁ := kid_records hi hj hgu hr hc
    have hc₁ : m₁.current = 1 := hr.current
    have hj₁ : joinedB m₁ 1 = false := (LockWord.joinedB_congr hr.threads ▸ hj :)
    obtain ⟨-, hlt, b, ho, hxb, hx0, hax, hfl⟩ := kid_facts hi₁ hu hgu
    refine WP.mono (Q := fun _ G₂ m₂ _ => m₂.current = 1 ∧ m₂.threads = m₁.threads ∧
      ∃ r', (proto v).inv (upd G₂ 1 (.kid r' gr x ax w true)) m₂) ?_ (by
        fsym [writeWorker_spec w hxb hx0 hax, kid_done hi₁ hgu])
    rintro ⟨⟩ G₂ m₂ n₂ ⟨hc₂, hth, r', hi₂⟩
    have hj₂ : joinedB m₂ 1 = false := (LockWord.joinedB_congr hth ▸ hj₁ :)
    have hg₂ := upd_self G₂ 1 (Gh.kid r' gr x ax w true)
    exact ⟨0, [1], 1, List.mem_singleton.mpr hc₂, (hb hi₂ hj₂ hg₂).1, (hb hi₂ hj₂ hg₂).2,
      fun m₃ hr₃ hc₃ =>
        have hi₃ := kid_records hi₂ hj₂ hg₂ hr₃ hc₃
        ⟨_, hi₃, r', gr, x, ax, w, rfl⟩⟩

/-! ## `main`: the two outcomes of `Group.async` -/

/-- The caller fallback that the emitter renders for `writeWorker` (`Group.async`). -/
abbrev fallback : Ptr × BitVec 32 → ConcM Tgt Unit := fun a =>
  (do let (capture0, capture1) := a; discard (Zig.ConcM.liftMem (writeWorker capture0 capture1)) : Zig.ConcM Tgt Unit)

/-- The common post of both outcomes of `Group.async` (`main` resumed, every stop's invariant):
fallback leaves `main` in `solo` with `out = v`; assignment leaves the child in the group. -/
def AfterAsync (B : Blks) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ ph w r, (ph = .solo ∧ w = v ∨ ph = .async) ∧
    Inv v (upd G 0 (.main ph w r B)) m

/-- Before the assignment `main` lends the group: it may use the group, which has no task. -/
theorem assign_lend {B : Blks} (hB : B.Ok) {hX hGr : Res} (hdX : FHeap.Disjoint hX.heap hGr.heap)
    (hg : grpA B none hGr) {G₁ : ThreadId → Gh} {m₁ : Mem} {w : BitVec 32} (hi₁ : Inv v G₁ m₁)
    (hg₁ : G₁ 0 = .main .solo w (rsum hX hGr) B) :
    FOwned (upd (ownOf G₁ m₁) 0 hX) hGr m₁ ∧ GroupCell B.g 0 [] m₁ ∧ GroupBlk B.g none m₁ := by
  have hG := grpA_res hB hg
  have hr : rest G₁ = rnil := by simp [rest, hg₁, Gh.lent, Ph.busy]
  have hown : ownOf G₁ m₁ 0 = rsum hX hGr := by
    simp [ownOf, joinedB, hi₁.t0, hg₁, Gh.res, Ph.busy]
  obtain ⟨ho, hc⟩ := (hr ▸ hi₁.own).lendGroup (Array.getElem?_eq_some_iff.mp hi₁.t0).1 hown hdX hG
  rw [rsum_rnil] at ho
  exact ⟨ho, hc, ho.groupBlk hG fun _ _ => rfl⟩

/-- An assigned or a deferred task (`gt`): thread 1, recorded in the group, gets `out`. The group's
operation recorded its accesses (`hr`) and stored the group's token, thread 1. -/
theorem assign_after {B : Blks} (hB : B.Ok) {hX hGr : Res} (hdX : FHeap.Disjoint hX.heap hGr.heap)
    (hx : flagA B.x B.ax B.kx 0 hX) (hg : grpA B none hGr) {G₁ : ThreadId → Gh} {m₁ m' m₂ : Mem}
    {child : ThreadId} {gt : Bool} (hi₁ : Inv v G₁ m₁)
    (hg₁ : G₁ 0 = .main .solo 0 (rsum hX hGr) B)
    (hf : ((Thread.forkWith gt).run { m₁ with current := 0 }).run = some (.ok (child, m')))
    (hr : m'.Records (GroupAt B.g) m₂) (hcell : GroupCell B.g 0 [child] m₂) :
    AfterAsync (v := v) B (upd G₁ child (.kid hX B.g B.x B.ax v false))
      (Mem.setGroup { m₂ with
        scOff := m₂.scOffIf true, groups := m₂.groups.push (B.g, .task child) } B.g
          (some child)) := by
  have hB' := hB
  have ho₁ := (assign_lend hB hdX hg hi₁ hg₁).1
  obtain ⟨hxb, hgb, hx0, hg0, hax, hag⟩ := hB
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi₁.main
  rw [hg₁] at h0; cases h0
  obtain ⟨hsz₁, hgr₁, hn₁⟩ := hsh
  obtain ⟨rfl, hth'⟩ := fork_threads hf
  have ho' := FOwned.fork (r₁ := rnil) (r₂ := hX) (ho₁.current 0) (by rw [hsz₁]; decide)
    (by rw [upd_self]; exact (rnil_rsum hX).symm) (fun _ => .inl rfl) hf
  have ho' := (((ho'.records hr (grpA_res hB' hg).cell).keep (m' := { m₂ with
    scOff := m₂.scOffIf true, groups := m₂.groups.push (B.g, .task m₁.threads.size) })
    rfl rfl rfl rfl rfl).setGroup (some 1) (grpA_res hB' hg) fun _ _ => rfl)
  rw [hsz₁] at ho' hcell ⊢
  have hjb' : joinedB m₂ = joinedB m₁ :=
    (LockWord.joinedB_congr hr.threads).trans (joinedB_fork hf)
  have hjb1 : joinedB m₁ 1 = false := by
    simp [joinedB, Array.getElem?_eq_none (show m₁.threads.size ≤ 1 by omega)]
  have hfe := hf
  rw [Proto.forkWith_run] at hfe
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfe
  obtain ⟨-, hm'⟩ := hfe
  have hcur' : m₂.current = 0 := by rw [hr.current, ← hm']
  have hgr' : m₂.groups = m₁.groups := by rw [hr.groups, ← hm']
  generalize hmf : Mem.setGroup _ B.g (some 1) = mf at ho' ⊢
  rw [Mem.setGroup_eq] at hmf
  have hth' : mf.threads = _ := (by rw [← hmf] : mf.threads = m₂.threads).trans (hr.threads.trans hth')
  have hgrf : mf.groups = m₂.groups.push (B.g, .task 1) := by rw [← hmf]
  refine ⟨by rw [← hmf]; exact hcur', .async, 0, hGr.setGroup B.g (some 1), .inr rfl, ?_⟩
  refine ⟨?_, fun u h g x ax w d hu => ?_, ⟨.async, 0, hGr.setGroup B.g (some 1), B, upd_self _ _ _,
    hB', sep_groupBytes_set hg _, ?_⟩, ?_, fun ph w r B₁ h0 _ => ?_⟩
  · have e : ownOf (upd (upd G₁ 1 (.kid hX B.g B.x B.ax v false)) 0
        (.main .async 0 (hGr.setGroup B.g (some 1)) B)) mf =
        upd (upd (upd (ownOf G₁ m₁) 0 hX) 0 rnil) 1 hX := by
      funext u
      unfold ownOf
      rw [show joinedB mf = joinedB m₂ by rw [← hmf]; rfl, hjb']
      by_cases h0 : u = 0
      · subst h0; simp [joinedB, upd, Gh.res, Ph.busy]
      · by_cases h1 : u = 1
        · subst h1; simp [hjb1, upd, Gh.res]
        · simp [upd, h0, h1]
    rw [e]; exact ho'
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases h1 : u = 1
      · subst h1; rw [upd_self] at hu; cases hu
        exact ⟨B.kx, sep_lift.mpr ⟨⟨hxb, hx0, hax⟩, hx⟩⟩
      · rw [upd_ne _ _ h1, hn₁ u (by unfold ThreadId at *; omega)] at hu; cases hu
  · refine ⟨by rw [hth']; simp [hsz₁], ⟨gt, by rw [hth', Array.getElem?_push, if_pos hsz₁.symm]⟩,
      by rw [hgrf, hgr', hgr₁]; rfl, ⟨hX, false, by simp [upd]⟩, fun u hu => ?_⟩
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega),
        hn₁ u (by unfold ThreadId at *; omega)]
  · rw [hth', Array.getElem?_push, if_neg (by omega)]; exact hi₁.t0
  · rw [upd_self] at h0; cases h0; exact hcell.congr (by rw [← hmf]) (by rw [← hmf])

/-- `main` stays in `solo` over its own steps and the operations of a group without a task: it has
the new resource `r'`, with `out = w'`. -/
theorem solo_keep {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {w w' : BitVec 32} {r r' : Res}
    (hi : Inv v (upd G 0 (.main .solo w r B)) m) (hB : B.Ok) (hma : MainA v B w' .solo r')
    (ho : FOwned (upd (ownOf (upd G 0 (.main .solo w r B)) m) 0 r') rnil m')
    (hth : m'.threads = m.threads) (hgr : m'.groups = #[]) :
    Inv v (upd G 0 (.main .solo w' r' B)) m' := by
  obtain ⟨ph, w₀, hm, B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hsz, -, hn⟩ := hsh
  refine ⟨?_, fun u h g x ax w d hu => ?_, ⟨.solo, w', r', B, upd_self _ _ _, hB, hma, ?_⟩, ?_,
    fun ph w r B₁ h0 hp => ?_⟩
  · have e := ownOf_upd (G := upd G 0 (.main .solo w r B)) (g := .main .solo w' r' B) hth
      (show joinedB m 0 = false by simp [joinedB, hi.t0])
    rw [upd_upd] at e
    rw [e]; exact ho
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      have := hn u (by unfold ThreadId at *; omega)
      rw [upd_ne _ _ h0, hu] at this; cases this
  · refine ⟨by rw [hth]; exact hsz, hgr, fun u hu => ?_⟩
    have hu0 : u ≠ 0 := by unfold ThreadId at *; omega
    have := hn u hu
    rw [upd_ne _ _ hu0] at this ⊢; exact this
  · rw [hth]; exact hi.t0
  · rw [upd_self] at h0; cases h0; cases hp

/-- The fallback's step: `main` wrote `v` to `out` itself and stays in `solo`. -/
theorem fallback_inv {G : ThreadId → Gh} {m m' : Mem} {B : Blks} {r₀ rQ : Res}
    (hB : B.Ok) (hi : Inv v (upd G 0 (.main .solo 0 r₀ B)) m)
    (ho : FOwned (upd (ownOf (upd G 0 (.main .solo 0 r₀ B)) m) 0 rQ) rnil m')
    (hq : (flagA B.x B.ax B.kx v ⋆
      up (bytesAt B.g B.ag 16 .stack (groupBytes none)) ⋆ bauth B.kg 16 .stack Frac.one) rQ)
    (hth : m'.threads = m.threads) (hgr : m'.groups = m.groups) :
    Inv v (upd G 0 (.main .solo v rQ B)) m' := by
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  exact solo_keep hi hB hq ho hth (hgr.trans hsh.2.1)

/-- Nobody awaits the group before `Group.async`. -/
theorem solo_unawaited {G : ThreadId → Gh} {m : Mem} {w : BitVec 32} {r : Res} {B : Blks}
    (hi : Inv v G m) (hg : G 0 = .main .solo w r B) : m.groupAwaited B.g = false := by
  obtain ⟨ph, w', h, B', h0, -, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  simp [Mem.groupAwaited, hsh.2.1]

/-- The group has no task, and so the null token, before `Group.async`. -/
theorem solo_token {G : ThreadId → Gh} {m : Mem} {w : BitVec 32} {r : Res} {B : Blks}
    (hi : Inv v G m) (hg : G 0 = .main .solo w r B) : none = (m.groupTasks B.g).back? := by
  obtain ⟨ph, w', h, B', h0, -, -, hsh⟩ := hi.main
  rw [hg] at h0; cases h0
  simp [Mem.groupTasks, hsh.2.1]

/-- **Both outcomes of `Group.async` establish `AfterAsync`.** Outcome 0 assigns thread 1 and
records it in the group; it gives `out` to the child. Outcome 1 runs `writeWorker(&out, v)` in
`main`, which keeps `out`. -/
theorem afterAsync_spec {σ : Type} {s : σ} (io : Io) (B : Blks) (hB : B.Ok) (c : Nat)
    (hc : c < groupAsyncOutcomes)
    (hX hGr : Res) (hdX : FHeap.Disjoint hX.heap hGr.heap) (hx : flagA B.x B.ax B.kx 0 hX)
    (hg : grpA B none hGr) {G : ThreadId → Gh} {m : Mem} {n : Nat} (hcur : m.current = 0)
    (hi : Inv v (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) :
    (proto v).WP 0 ((groupAsyncOutcomeC c B.g io (Tgt.writeWorker_task B.g (B.x, v))
      (fallback (B.x, v)) : CM Tgt σ Unit).run s)
      (fun r G' m' _ => r.2 = s ∧ AfterAsync (v := v) B G' m') G m n := by
  have hB' := hB
  obtain ⟨hxb, hgb, hx0, hg0, hax, -⟩ := hB
  obtain ⟨ph, w, hm, B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hsz, hgr, hn⟩ := hsh
  unfold groupAsyncOutcomes at hc
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · -- Assignment: thread 1 gets `out`.
    simp only [groupAsyncOutcomeC]
    refine WP.groupAsyncC (io := io) fun k _ => ⟨.main .solo 0 (rsum hX hGr) B, hi,
      fun G₁ m₁ hg₁ hi₁ =>
        have ⟨ho₁, hc₁, hb₁⟩ := assign_lend hB' hdX hg hi₁ hg₁
        ⟨.kid hX B.g B.x B.ax v false, [], none, ⟨_, _, rfl⟩, ho₁.csize, solo_unawaited hi₁ hg₁,
          solo_token hi₁ hg₁, hb₁, hc₁, fun child m' m₂ hf hr hc₂ => ?_⟩⟩
    exact ⟨rfl, assign_after hB' hdX hx hg hi₁ hg₁ hf hr hc₂⟩
  · -- Fallback: `main` runs the task with `out`, which it keeps.
    simp only [groupAsyncOutcomeC, if_neg (show (1 : Nat) ≠ 0 by decide)]
    refine WP.callC ?_
    show (proto v).WP 0 ((fun _ => ()) <$> ConcM.liftMem (writeWorker B.x v)) _ G m n
    have ho : FOwned (ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) rnil m := hi.own
    have hown : ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m 0 = rsum hX hGr := by
      simp [ownOf, joinedB, hi.t0, Gh.res, Ph.busy]
    have ho' : FOwned (upd (ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) 0 (rsum hX hGr))
        rnil m := by
      rw [(congrArg (upd (ownOf (upd G 0 (.main .solo 0 (rsum hX hGr) B)) m) 0) hown.symm).trans
        (upd_same _ 0)]
      exact ho
    have hP : (flagA B.x B.ax B.kx 0 ⋆ grpA B none) (rsum hX hGr) := ⟨hX, hGr, hdX, rfl, hx, hg⟩
    have hth : 0 < m.threads.size := by rw [hsz]; decide
    clear ho hown
    fsym [writeWorker_spec v hxb hx0 hax, fallback_inv hB' hi]
  · -- Deferred: thread 1 is recorded in the group and starts only at `Group.await`.
    simp only [groupAsyncOutcomeC, if_neg (show (2 : Nat) ≠ 0 by decide),
      if_neg (show (2 : Nat) ≠ 1 by decide)]
    refine WP.groupDeferC (io := io) fun k _ => ⟨.main .solo 0 (rsum hX hGr) B, hi,
      fun G₁ m₁ hg₁ hi₁ =>
        have ⟨ho₁, hc₁, hb₁⟩ := assign_lend hB' hdX hg hi₁ hg₁
        ⟨.kid hX B.g B.x B.ax v false, [], none, ⟨_, _, rfl⟩, fun _ => .inr ⟨_, _, _, _, _, rfl⟩,
          ho₁.csize, solo_unawaited hi₁ hg₁, solo_token hi₁ hg₁, hb₁, hc₁,
          fun child m' m₂ hf hr hc₂ => ?_⟩⟩
    exact ⟨rfl, assign_after hB' hdX hx hg hi₁ hg₁ hf hr hc₂⟩

/-! ## `main`: `Group.await` -/

/-- After `Group.await`: `main` owns `out = v` and the group, and no task is outstanding. -/
def Final (B : Blks) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ ph r, (ph = .solo ∨ ph = .joined) ∧ Inv v (upd G 0 (.main ph v r B)) m

/-- The change of `errno` that ends the await keeps `Final`. -/
theorem Final.changeErrno {B : Blks} {G : ThreadId → Gh} {m : Mem} (hc : m.current = 0)
    (h : ∃ ph r, (ph = .solo ∨ ph = .joined) ∧ Inv v (upd G 0 (.main ph v r B)) m) :
    Final (v := v) B G m.changeErrno := by
  obtain ⟨ph, r, hph, hi⟩ := h
  exact ⟨m.changeErrno_current.trans hc, ph, r, hph, ErrnoStable.changeErrno (P := proto v) hi
    (hc.symm ▸ (Array.getElem?_eq_some_iff.mp hi.t0).1)⟩

/-- `main` starts the await while it has no task (`solo`): it lends the group for the operations'
accesses. -/
theorem solo_lend {B : Blks} {G : ThreadId → Gh} {m : Mem} {w : BitVec 32} {r : Res} {A : FAssn}
    (hi : Inv v (upd G 0 (.main .solo w r B)) m) (hB : B.Ok) (hma : (A ⋆ grpA B none) r) :
    ∃ rX rG, r = rsum rX rG ∧ A rX ∧ grpA B none rG ∧
      FOwned (upd (ownOf (upd G 0 (.main .solo w r B)) m) 0 rX) rG m ∧ GroupCell B.g 0 [] m ∧
      GroupBlk B.g none m := by
  obtain ⟨rX, rG, hd, rfl, hX, hG⟩ := hma
  exact ⟨rX, rG, rfl, hX, hG, assign_lend hB hd hG hi (upd_self _ _ _)⟩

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
    obtain ⟨rX, rG, rfl, hX, hG, ho, hcell, hblk⟩ := solo_lend hi hB hma
    have hGr := grpA_res hB hG
    have htasks : m.groupTasks B.g = #[] := by simp [Mem.groupTasks, hgr]
    obtain ⟨m₂, hrun, hr', hcell⟩ := Thread.groupTake_run (g := B.g) (ts := [])
      (by simp [Mem.groupAwaited, hgr]) hblk (by rw [hc]; exact hcell) (by rw [htasks]; rfl)
    rw [htasks, hgr] at hrun
    rw [hc] at hcell
    have ho := ho.records hr' hGr.cell
    have hc₂ := hr'.current.trans hc
    refine WP.bind (WP.callMC_ok hrun (by show m₂.threads.size = _; rw [hr'.threads]) ?_)
    -- `main` is not an `Io` task: no cancelation point (C05).
    refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
    rw [isTask_run] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨hb, rfl⟩ := hr
    obtain rfl : b = false := by rw [← hb]; simp [hc₂]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind]
    rw [← Array.forIn_toList]
    simp only [List.forIn_nil, StateT.run_pure, pure_bind]
    refine WP.bind (WP.bind (WP.groupDone_block (t := 0) (g := B.g) (tids := #[]) (rG := rG)
      (ho.keep rfl rfl rfl rfl rfl) hc₂
      (by show 0 < m₂.threads.size; rw [hr'.threads, hsz]; decide) (hcell.congr rfl rfl) hG
      (fun _ => rfl) hX (by rw [hB.2.2.2.1]; simpa using hB.2.2.2.2.2) nofun
      fun m₃ r₃ ho₃ hF₃ hc₃ hth₃ hgr₃ => WP.pure' (WP.callC (WP.errnoReturn
        ⟨rfl, .changeErrno hc₃ ⟨.solo, r₃, .inl rfl, solo_keep hi hB hF₃ ho₃ ?_ ?_⟩⟩))))
    · exact hth₃.trans hr'.threads
    · rw [hgr₃]; simp
  · -- Assignment: take thread 1 from the group and join it.
    obtain ⟨hsz, ⟨gt, r1⟩, hgr, hk1, hn⟩ := hsh
    have hG := grpA_res hB hma
    have hrest : rest (upd G 0 (.main .async w h B)) = h := by simp [rest, Gh.lent, Ph.busy]
    have ho := hi.own
    rw [hrest] at ho
    have htasks : m.groupTasks B.g = #[1] := by simp [Mem.groupTasks, hgr, GroupEntry.task?]
    obtain ⟨m₂, hrun, hr', hcell⟩ := Thread.groupTake_run (g := B.g) (ts := [1])
      (by simp [Mem.groupAwaited, hgr, GroupEntry.isAwaiter]) (ho.groupBlk hG fun _ _ => rfl)
      (by rw [hc]; exact hi.grp _ _ _ _ (upd_self _ _ _) rfl) (by rw [htasks]; rfl)
    rw [htasks, hgr, hc] at hrun
    rw [hc] at hcell
    have ho := ho.records hr' hG.cell
    have hc₂ := hr'.current.trans hc
    have hth₂ := hr'.threads
    refine WP.bind (WP.callMC_ok hrun (by show m₂.threads.size = _; rw [hth₂]) ?_)
    -- `main` is not an `Io` task: no cancelation point (C05).
    refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
    rw [isTask_run] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨hb, rfl⟩ := hr
    obtain rfl : b = false := by rw [← hb]; simp [hc₂]
    refine ⟨rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hm₃ : ({ m₂ with scOff := _, groups := _ } : Mem) = m₃
    have hth₃ : m₃.threads = m.threads := by rw [← hm₃]; exact hth₂
    have hc₃ : m₃.current = 0 := by rw [← hm₃]; exact hc₂
    have hgr₃ : m₃.groups = #[(B.g, .awaiter 0)] := by rw [← hm₃]; simp
    rw [← hth₃] at r1
    -- the join call consumes the handle
    have hiT : Inv v (upd G 0 (.main .taken w h B))
        (m₃.claimed 1 { spawner := 0, joined := false, gated := gt }) := by
      refine ⟨?_, fun u h₀ g x ax w₀ d hu => ?_, ⟨.taken, w, h, B, upd_self _ _ _, hB, hma,
        claimed_size.trans (by rw [hth₃]; exact hsz), ⟨gt, (claimed_rec r1).trans (by rw [hc₃])⟩,
        hgr₃, ?_, ?_⟩, (claimed_ne (by decide)).trans (by rw [hth₃]; exact hi.t0),
        fun ph w r B₁ h0 _ => ?_⟩
      · have e : ownOf (upd G 0 (.main .taken w h B))
            (m₃.claimed 1 { spawner := 0, joined := false, gated := gt }) =
            ownOf (upd G 0 (.main .async w h B)) m := by
          funext u; unfold ownOf
          rw [joinedB_claimed r1, LockWord.joinedB_congr hth₃]
          by_cases h0 : u = 0
          · subst h0; simp [joinedB, upd, Gh.res, Ph.busy]
          · simp only [upd, h0, ↓reduceIte]
        have ho₃ : FOwned (ownOf (upd G 0 (.main .async w h B)) m) h m₃ := by
          rw [← hm₃]; exact ho.keep rfl rfl rfl rfl rfl
        rw [e]; exact ho₃.setThread _ _ fun _ => by rw [Mem.tlsOf, r1]; rfl
      · by_cases h0 : u = 0
        · subst h0; rw [upd_self] at hu; cases hu
        · rw [upd_ne _ _ h0] at hu
          exact hi.kids u h₀ g x ax w₀ d (by rw [upd_ne _ _ h0]; exact hu)
      · obtain ⟨hk, d, e⟩ := hk1
        exact ⟨hk, d, by rw [upd_ne _ _ (by decide)] at e ⊢; exact e⟩
      · intro u hu
        have := hn u hu
        rw [upd_ne _ _ (by unfold ThreadId at *; omega)] at this ⊢; exact this
      · rw [upd_self] at h0; cases h0
        have hcell₃ : GroupCell B.g 0 [1] m₃ := by rw [← hm₃]; exact hcell.congr rfl rfl
        exact hcell₃.congr rfl rfl
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, StateT.run_bind, bind_assoc]
    refine WP.bind (WP.joinC (tid := 1) (rec := { spawner := 0, joined := false, gated := gt }) r1
      (handleOpen_own r1 hc₃.symm rfl rfl (.inr (by simp [hgr₃])))
      (by show (1 : Nat) ≠ m₃.current; rw [hc₃]; decide)
      fun k _ => ⟨.main .taken w h B, hiT, fun G₁ m₁ hg₁ hi₁ => ?_⟩)
    obtain ⟨ph, w₁, hm, B', h0, -, hma₁, hsh⟩ := hi₁.main
    rw [hg₁] at h0; cases h0
    obtain ⟨hsz₁, ⟨gt₁, r1₁⟩, hgr₁, ⟨hk, dk, hk1₁⟩, hn₁⟩ := hsh
    have hcyc : Thread.joinCycle m₁ 0 = false :=
      joinCycle_of_free fun r hr => .inl (by rw [hi₁.t0] at hr; cases hr; rfl)
    refine ⟨fun _ => ⟨by exact Nat.zero_lt_succ _, by rw [hsz₁]; decide, .inl ⟨_, _, _, rfl⟩, by
      have hr := r1₁
      simp [Thread.joinValid, Mem.isGated, hr, hgr₁, hcyc]⟩, fun hfin m₂ hj => ?_⟩
    obtain ⟨hk', g', x', ax', w', hf1⟩ := hfin
    rw [hf1] at hk1₁; cases hk1₁
    obtain ⟨bo, hka1⟩ := hi₁.kids 1 _ _ _ _ _ _ hf1
    obtain ⟨⟨hbo, -, -⟩, hka1⟩ := sep_lift.mp hka1
    rw [hB.1] at hbo; cases hbo
    simp only [↓reduceIte] at hka1
    obtain ⟨hc₂, hth₂⟩ := join_threads r1₁ hj
    have ho₁ := hi₁.own
    rw [show rest G₁ = h by simp [rest, hg₁, Gh.lent, Ph.busy]] at ho₁
    have e0 : ownOf G₁ m₁ 0 = rnil := by simp [ownOf, joinedB, hg₁, hi₁.t0, Gh.res, Ph.busy]
    have e1 : ownOf G₁ m₁ 1 = hk := by
      have r : m₁.threads[1]? = some { spawner := 0, joined := false, gated := gt₁, joiner := some 0 } := r1₁
      simp [ownOf, joinedB, r, hf1, Gh.res]
    -- the child's part is its flag, without read shares: the join gathers none
    have ho₂ := FOwned.join (ho₁.current 0) (by rw [hsz₁]; decide) (by decide) hj
      (.none fun l => .inr (by rw [e1]; exact flagA_unshared _ _ _ _ hk hka1 l))
    rw [e0, e1, rnil_rsum] at ho₂
    have hcell₂ := (hi₁.grp _ _ _ _ hg₁ rfl).joinLast hj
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
    -- the end of the await: the group has no awaiter, and `main` has its block back
    refine WP.bind (WP.bind (WP.groupDone_block (t := 0) (g := B.g) (tids := #[1]) (rG := h)
      ho₂ hc₂ (by rw [hth₂, Array.size_setIfInBounds, hsz₁]; decide) hcell₂ hma₁ (by simp) hka1
      (by rw [hB.2.2.2.1]; simpa using hB.2.2.2.2.2) nofun
      fun m₃ r₃ ho₃ hF₃ hc₃ hth₃ hgr₃ => WP.pure' (WP.callC (WP.errnoReturn
        ⟨rfl, .changeErrno hc₃ ⟨.joined, r₃, .inr rfl, ?_, fun u h₀ g x ax w₀ d hu => ?_,
        ⟨.joined, v, r₃, B, upd_self _ _ _, hB, hF₃, ?_⟩, ?_, fun ph w r B₁ h0 hp => ?_⟩⟩))))
    · have e : ownOf (upd G₁ 0 (.main .joined v r₃ B)) m₃ =
          upd (upd (ownOf G₁ m₁) 1 rnil) 0 r₃ := by
        funext u
        unfold ownOf
        rw [LockWord.joinedB_congr hth₃, hjb₂]
        by_cases h0 : u = 0
        · subst h0; simp [joinedB, hi₁.t0, upd, Gh.res, Ph.busy]
        · by_cases h1 : u = 1
          · subst h1; simp [upd]
          · simp [upd, h0, h1]
      rw [e]; exact ho₃
    · by_cases h0 : u = 0
      · subst h0; rw [upd_self] at hu; cases hu
      · rw [upd_ne _ _ h0] at hu; exact hi₁.kids u _ _ _ _ _ _ hu
    · refine ⟨by rw [hth₃, hth₂, Array.size_setIfInBounds, hsz₁], ?_, by
          rw [hgr₃, hgr₂, hgr₁]; simp,
        ⟨hk, by rw [upd_ne _ _ (by decide)]; exact hf1⟩, fun u hu => ?_⟩
      · refine ⟨gt₁, ?_⟩; rw [hth₃, hth₂, Array.getElem?_setIfInBounds_self_of_lt (by rw [hsz₁]; decide)]
      · rw [upd_ne _ _ (by unfold ThreadId at *; omega), hn₁ u hu]
    · rw [hth₃, hth₂, Array.getElem?_setIfInBounds_ne (by decide)]; exact hi₁.t0
    · rw [upd_self] at h0; cases h0; cases hp

/-- After `Group.await`, every handle is consumed. -/
theorem final_joined {G : ThreadId → Gh} {m : Mem} {ph : Ph} {w : BitVec 32} {r : Res}
    {B : Blks} (hph : ph = .solo ∨ ph = .joined) (hi : Inv v (upd G 0 (.main ph w r B)) m) :
    allConsumed m := by
  obtain ⟨ph', w', h', B', h0, -, -, hsh⟩ := hi.main
  rw [upd_self] at h0; cases h0
  intro r hr
  obtain ⟨i, hil, rfl⟩ := Array.mem_iff_getElem.mp hr
  have hget : m.threads[i]? = some m.threads[i] := Array.getElem?_eq_getElem hil
  rcases hph with rfl | rfl
  · have : i = 0 := by have := hsh.1; omega
    subst this; rw [Option.some.inj (hget.symm.trans hi.t0)] <;> rfl
  · obtain ⟨hsz, ⟨gt, r1⟩, -⟩ := hsh
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Option.some.inj (hget.symm.trans hi.t0)] <;> rfl
    · rw [Option.some.inj (hget.symm.trans r1)] <;> rfl

/-! ## `main` -/

/-- **The protocol's step at `Group.async`**, from the two fresh blocks of `main` (`out = 0`,
the group at `.init`): every resource outcome reaches `AfterAsync` (`afterAsync_spec`). -/
theorem wp_async {σ : Type} {s : σ} {io : Io} {x g : Ptr} {kx kg : BlockId} {ax ag : Nat}
    {r : Res} {m : Mem} {n : Nat} {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m) (hc : m.current = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hgr : m.groups = #[])
    (hxb : x.block = some kx) (hx0 : x.off = 0) (hgb : g.block = some kg) (hg0 : g.off = 0)
    (hax : ax % 4 = 0) (hag : ag % 8 = 0)
    (hA : ((up (bytesAt g ag 16 .stack
        (writeBytes (Array.replicate 16 Byte.undef) 0 (Enc.encode IoGroup.init))) ⋆
        bext kg 16 .stack) ⋆
      up (bytesAt x ax 4 .stack (writeBytes (Array.replicate 4 Byte.undef) 0
        (Enc.encode (0 : BitVec 32)))) ⋆ bauth kx 4 .stack Frac.one) r)
    (hk : ∀ G₁ m' n', AfterAsync (v := v) ⟨x, g, kx, kg, ax, ag⟩ G₁ m' → Q ((), s) G₁ m' n') :
    (proto v).WP 0 ((groupAsyncWithPolicyC .fallible g io (Tgt.writeWorker_task g (x, v))
      ((fun _ => ()) <$> ConcM.liftMem (writeWorker x v)) : CM Tgt σ Unit).run s) Q
      (fun _ => .none) m n := by
  rw [writeBytes_all (by rw [Array.size_replicate]; exact enc_group), encode_group,
    writeBytes_all (by simp [LawfulEnc.size_encode_u32])] at hA
  obtain ⟨hGr, hX, hd, rfl, hgF, hxF⟩ := hA
  let B : Blks := ⟨x, g, kx, kg, ax, ag⟩
  have hB : B.Ok := ⟨hxb, hgb, hx0, hg0, hax, hag⟩
  have hgA : grpA B none hGr := hgF
  have hdX := FHeap.Disjoint.symm hd
  replace ho : FOwned (upd (fun _ => rnil) 0 (rsum hX hGr)) rnil m := by
    rw [← rsum_comm hd]; exact ho
  have hi₀ : Inv v (upd (fun _ => .none) 0 (.main .solo 0 (rsum hX hGr) B)) m := by
    refine ⟨?_, fun u h g x ax w dn hu => ?_, ⟨.solo, 0, rsum hX hGr, B, upd_self _ _ _, hB,
      ⟨hX, hGr, hdX, rfl, hxF, hgA⟩, by rw [hth]; rfl, hgr, fun u hu => ?_⟩, by rw [hth]; rfl,
      fun ph w r B₁ h0 hp => by rw [upd_self] at h0; cases h0; cases hp⟩
    · have e : ownOf (upd (fun _ => .none) 0 (.main .solo 0 (rsum hX hGr) B)) m =
          upd (fun _ => rnil) 0 (rsum hX hGr) := by
        funext u
        by_cases hu : u = 0
        · subst hu; simp [ownOf, joinedB, hth, upd, Gh.res, Ph.busy]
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
    (hk : ∀ G₁ m' n' (own : ThreadId → Res) rO rM, m'.current = 0 →
      FOwned (upd own 0 rM) rO m' → 0 < m'.threads.size →
      (flagA x ax kx v ⋆ (up (bytesAt g ag 16 .stack (groupBytes none)) ⋆ bext kg 16 .stack)) rM →
      allConsumed m' → Q (.ok (), s) G₁ m' n') :
    (proto v).WP 0 ((groupAwaitC g io : CM Tgt σ _).run s) Q G m n := by
  refine WP.mono ?_ (await_spec io ⟨x, g, kx, kg, ax, ag⟩ h)
  rintro r G₃ m₇ d₃ ⟨rfl, hc₇, ph, rM, hph, hi₇⟩
  obtain ⟨ph', w', h', B', h0, -, hma, -⟩ := hi₇.main
  rw [upd_self] at h0; cases h0
  have hM : (flagA x ax kx v ⋆ grpA ⟨x, g, kx, kg, ax, ag⟩ none) rM := by
    rcases hph with rfl | rfl <;> exact hma
  obtain ⟨hX₇, hG₇, hd₇, rfl, hx₇, hg₇⟩ := hM
  have hbusy : ph.busy = false := by rcases hph with rfl | rfl <;> rfl
  refine hk _ _ _ (ownOf (upd G₃ 0 (.main ph v (rsum hX₇ hG₇) ⟨x, g, kx, kg, ax, ag⟩)) m₇)
    (rest (upd G₃ 0 (.main ph v (rsum hX₇ hG₇) ⟨x, g, kx, kg, ax, ag⟩))) _ hc₇ ?_
    (Array.getElem?_eq_some_iff.mp hi₇.t0).1 ⟨hX₇, hG₇, hd₇, rfl, hx₇, hg₇⟩
    (final_joined hph hi₇)
  have hown : ownOf (upd G₃ 0 (.main ph v (rsum hX₇ hG₇) ⟨x, g, kx, kg, ax, ag⟩)) m₇ 0 =
      rsum hX₇ hG₇ := by
    simp [ownOf, joinedB, hi₇.t0, Gh.res, hbusy]
  rw [(congrArg (upd _ 0) hown.symm).trans (upd_same _ 0)]
  exact hi₇.own

theorem main_spec (σ : Placement) (io : Io) (lim : Option Nat) (d : Nat) :
    (proto v).WP 0 (groupAsync io v) (QM v) (fun _ => .none)
      { ({ mem0 σ with spawnLimit := lim } : Mem) with current := 0 } d := by
  unfold groupAsync
  obtain ⟨ho, hpl, hth, hat, hq, hb, hgr⟩ := start_facts σ lim
  fsym [FTriple.allocStackDrop 16 8, enc_group, wp_async, wp_await, flagA_load,
    allConsumed_of_threads]

/-! ## The results -/

/-- **`groupAsync io v` returns `.ok v` under every schedule, every resource outcome, every
initial budget and every placement**, and joins every thread it spawned. Assigned and fallback
executions both reach this declared contract (`afterAsync_spec`). -/
theorem groupAsync_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {lim : Option Nat} {fuel : Nat} {o : Nat → Nat}
    {r : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (groupAsync io v) { mem0 σ with spawnLimit := lim }).run =
      some (.ok (r, m))) :
    r = .ok v ∧ allConsumed m := by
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
