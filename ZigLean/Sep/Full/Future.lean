import ZigLean.Conc.FutureLemmas
import ZigLean.Sep.Full.ThreadOwned
import ZigLean.Conc.Base.Lock

/-!
# The future protocol in strict mode, over the threads' parts (C08)

`ZigLean/Conc/FutureLemmas.lean` has the future protocol of partial correctness over the raw
memory (`futureProto`). This file states it in the full-state logic (`docs/sep-threads.md`), in
strict mode (`Proto.strict`), so that a client's `run_safe` shows that no schedule gives an error:
every load, store and free of `Io.async`, `await` and `cancel` succeeds, the task is joined once,
by its spawner, after it has ended.

- **Ownership** (as `Proofs/Threads/Disjoint.lean`): each thread owns its part (`FOwned`). The
  spawner allocates the runtime record (`Future.slotAlloc`, a heap block) and owns it whole; at the
  spawn it gives the record's result bytes (from `Future.resultOff` to the record's end,
  `resCells`) and the task's captured resource (`Cap`) to the task (`FOwned.fork`); the task
  writes its result there (`Future.complete`); at the join the spawner takes the task's part back
  (`FOwned.join`), reads the result and frees the whole record (`Future.take`). The record's first
  word (the task's thread id) stays the spawner's throughout.
- **Ghost values** (`Gh`): `main` has its part and its table of pending futures (each pending
  task's thread and spawn target; any number, in any order of consumption); a task has its part,
  its spawn target, the record's address and whether it has completed.
- **The invariant** (`Inv`): the parts (`FOwned` of `ownOf`), the threads' records (all spawned
  by `main`, none gated; every task in `main`'s table live and not joined, every other thread
  joined), and each task's part (`TaskA`: its result bytes undefined and its capture before
  completion; a result satisfying `R` and the capture's end state `Done` after).
- **Scope**: the spawner and consumer of every future is `main` (thread 0), a hypothesis of this
  protocol instance (the restriction R3, consumer = spawner, of the hand model; a future
  awaited by another thread is rejected by the model, `Thread.join`).

`main` between its stops is described by `Inv … (upd G 0 (.main r tbl)) m` with `m.current = 0`
and an assertion about its part `r` (`Inv.mainStep` carries it over a `MemM` step of `main`).
-/

namespace Zig
namespace Full
namespace FutureS

open Conc Proto FAssn

/-! ## Ghost values

The protocol's parameters are what a client states about its futures: the record of a spawn
target (`slotOf`, the generated `Tgt.<worker>_future` constructors), the resource that the task
receives with its captures (`Cap`, `emp` for by-value captures), the end state of that resource
for the task's result (`Done`), and the result's property (`R`). -/

/-- A thread's ghost value. -/
inductive Gh (Tgt : Type) where
  | none
  /-- `main`: it owns `r`; its pending futures are the tasks `(c, tgt)` of `tbl` (thread `c`,
  spawn target `tgt`). -/
  | main (r : Res) (tbl : List (ThreadId × Tgt))
  /-- A task of the spawn target `tgt`, whose record is at address `A`: it owns `r`; `done`: it
  wrote its result. -/
  | task (r : Res) (tgt : Tgt) (A : Nat) (done : Bool)

variable {Tgt α : Type} [Enc α]

/-- The resource that a thread owns. -/
def Gh.res : Gh Tgt → Res
  | .main r _ | .task r _ _ _ => r
  | .none => rnil

/-- The threads' parts: a joined thread owns nothing. -/
def ownOf (G : ThreadId → Gh Tgt) (m : Mem) (u : ThreadId) : Res :=
  if joinedB m u then rnil else (G u).res

variable (α) in
/-- The number of the record's bytes from the result on: the result and the record's padding. -/
abbrev resLen : Nat := Future.size α - Future.resultOff α

variable (α) in
/-- The record's bytes from the result on (address `A`): the result cells that the task owns. -/
def resCells (slot : Ptr) (A : Nat) (bs : Array Byte) : FAssn :=
  up (bytesAt (slot.add (Future.resultOff α : Int)) A (Future.size α) .heap bs)

variable (α) in
/-- The result bytes before the task completes: undefined, as `alloc` made them. -/
abbrev resPending : Array Byte := Array.replicate (resLen α) .undef

/-- The result bytes after `Future.complete` of `v`. -/
abbrev resDone (v : α) : Array Byte := writeBytes (resPending α) 0 (Enc.encode v)

variable (α) in
/-- The record's whole extent (`bext`, all its shares) and its address: the task holds them while
it runs, so that its store of the result passes the model's check also for a zero-size result
(`FTotalTriple.store_zeroSize`: a share fixes neither the block's kind nor its first live offset),
and the join gives them back, so the spawner's `free` (`FTotalTriple.free`) gets the full
extent on every path (await, cancel). -/
def recExt (slot : Ptr) (A : Nat) : FAssn :=
  FAssn.ex fun b : BlockId => ⟪slot.block = some b ∧ slot.off = 0 ∧ A % Future.align α = 0⟫ ⋆
    (bext b (Future.size α) .heap ⋆ known b A)

variable (slotOf : Tgt → Option Ptr) (Cap : Tgt → FAssn) (Done : Tgt → α → FAssn) (R : α → Prop)

variable (α) in
/-- A task's part at its start: its record's undefined result bytes, the record's extent
(`recExt`) and its capture (`proto`'s `init`). -/
def TaskStart (tgt : Tgt) (A : Nat) : FAssn :=
  FAssn.ex fun slot : Ptr => ⟪slotOf tgt = some slot⟫ ⋆
    ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt)

/-- A task's part at a stop: its record's result bytes and the record's extent (`recExt`);
before completion the result bytes are undefined and the rest is the task's own (its capture
as its body left it); after, they hold a result that satisfies `R`, and the capture is at its
end state. -/
def TaskA (tgt : Tgt) (A : Nat) : Bool → FAssn
  | false => FAssn.ex fun slot : Ptr => ⟪slotOf tgt = some slot⟫ ⋆
      ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ fun _ => True)
  | true => FAssn.ex fun slot : Ptr => FAssn.ex fun v : α =>
      ⟪slotOf tgt = some slot ∧ R v⟫ ⋆
        ((resCells α slot A (resDone v) ⋆ recExt α slot A) ⋆ Done tgt v)

variable {slotOf Cap Done R} in
/-- **The full extent comes back at the join**: a task's part, pending or completed, holds its
record's whole extent; the join (`FOwned.join`) gives the task's part to the spawner, whose
`free` of the record needs exactly that extent. -/
theorem TaskA.ext {tgt : Tgt} {A : Nat} {d : Bool} {r : Res}
    (h : TaskA slotOf Done R tgt A d r) : ∃ slot b, slotOf tgt = some slot ∧
      slot.block = some b ∧ slot.off = 0 ∧ ∃ F : FAssn, (bext b (Future.size α) .heap ⋆ F) r := by
  cases d with
  | false =>
    obtain ⟨slot, hs⟩ := h
    obtain ⟨hsl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, -⟩ := sep_lift.mp hs
    obtain ⟨⟨hpb, h0, -⟩, he⟩ := sep_lift.mp hb
    exact ⟨slot, b, hsl, hpb, h0, (Within.refl (bext b (Future.size α) .heap)).sepL.sepR.sepL
      (R := fun _ : Res => True) _ ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, he⟩, trivial⟩⟩
  | true =>
    obtain ⟨slot, v, hs⟩ := h
    obtain ⟨⟨hsl, -⟩, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, hcap⟩ := sep_lift.mp hs
    obtain ⟨⟨hpb, h0, -⟩, he⟩ := sep_lift.mp hb
    exact ⟨slot, b, hsl, hpb, h0, (Within.refl (bext b (Future.size α) .heap)).sepL.sepR.sepL _
      ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, he⟩, hcap⟩⟩

/-- The threads after `main`'s table `tbl` of pending futures: each task `(c, tgt)` of the table
is a live thread of `main` with that target, listed once; every other spawned thread has been
joined. -/
def Pending (G : ThreadId → Gh Tgt) (m : Mem) (tbl : List (ThreadId × Tgt)) : Prop :=
  (∀ c tgt, (c, tgt) ∈ tbl → 0 < c ∧ m.threads[c]? = some { spawner := 0, joined := false } ∧
    ∃ r A d, G c = .task r tgt A d) ∧
  (∀ u, 0 < u → u < m.threads.size → (∀ tgt, (u, tgt) ∉ tbl) → joinedB m u = true) ∧
  (tbl.map Prod.fst).Nodup

/-- The invariant (module doc). -/
structure Inv (G : ThreadId → Gh Tgt) (m : Mem) : Prop where
  own : ∃ rO, FOwned (ownOf G m) rO m
  t0 : m.threads[0]? = some { spawner := 0, joined := true }
  spawner0 : ∀ r ∈ m.threads, r.spawner = 0 ∧ r.gated = false
  tasks : ∀ u r tgt A d, G u = .task r tgt A d → 0 < u ∧ TaskA slotOf Done R tgt A d r
  main : ∃ r tk, G 0 = .main r tk ∧ Pending G m tk
  outside : ∀ u, m.threads.size ≤ u → G u = .none
  /-- A task that has not completed is not joined (it still owns its part, `ownOf`). -/
  pend : ∀ u r tgt A, G u = .task r tgt A false → joinedB m u = false

/-- The protocol, in strict mode: a task starts with its part (`TaskStart`: its record's result
cells and extent, and its capture), and ends completed. -/
def proto : Proto Tgt (Gh Tgt) where
  inv := Inv slotOf Done R
  init tgt g := ∃ r A, g = .task r tgt A false ∧ TaskStart α slotOf Cap tgt A r
  fin g := ∃ r tgt A, g = .task r tgt A true
  strict := true

theorem proto_strict : (proto slotOf Cap Done R).strict = true := rfl

theorem proto_cost : (proto slotOf Cap Done R).cost = none := rfl

theorem proto_spawnFails : (proto slotOf Cap Done R).spawnFails = false := rfl

/-! ## The parts over a step of `main` -/

variable {slotOf Cap Done R}

/-- `main` is never joined. -/
theorem joinedB_zero (m : Mem) : joinedB m 0 = false := by simp [joinedB]

/-- A step that keeps the threads changes only the part of the thread whose ghost value
changes. -/
theorem ownOf_upd {G : ThreadId → Gh Tgt} {m m' : Mem} {t : ThreadId} {g : Gh Tgt}
    (ht : m'.threads = m.threads) (hj : joinedB m t = false) :
    ownOf (upd G t g) m' = upd (ownOf G m) t g.res := by
  funext w
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  unfold ownOf
  rw [hjb]
  by_cases hw : w = t
  · subst hw; simp only [upd_self]; rw [hj]; rfl
  · rw [upd_ne _ _ hw, upd_ne _ _ hw]

/-- The threads' records after a step that keeps them: `Pending` stays. -/
theorem Pending.of_threads {G : ThreadId → Gh Tgt} {m m' : Mem}
    {tk : List (ThreadId × Tgt)} (ht : m'.threads = m.threads) (h : Pending G m tk) :
    Pending G m' tk := by
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  obtain ⟨hl, hj, hn⟩ := h
  exact ⟨fun c tgt hc => by rw [ht]; exact hl c tgt hc,
    fun u hu hs hn' => by rw [hjb]; exact hj u hu (ht ▸ hs) hn', hn⟩

/-- `Pending` reads the ghost values of the tasks in the table only: a change of `main`'s
keeps it. -/
theorem Pending.upd_main {G : ThreadId → Gh Tgt} {m : Mem} {tk : List (ThreadId × Tgt)}
    {g : Gh Tgt} (h : Pending G m tk) : Pending (upd G 0 g) m tk := by
  obtain ⟨hl, hj, hn⟩ := h
  refine ⟨fun c tgt hc => ?_, hj, hn⟩
  obtain ⟨hc0, hr, r, A, d, hg⟩ := hl c tgt hc
  exact ⟨hc0, hr, r, A, d, by rw [upd_ne _ _ (Nat.ne_of_gt hc0)]; exact hg⟩

/-- **A `MemM` step of `main`** that keeps the threads (`WP.liftMem_fowned`'s continuation):
`main`'s new part `r'` with the same pending futures, the invariant at `main`'s next stop. -/
theorem Inv.mainStep {G : ThreadId → Gh Tgt} {m m' : Mem} {r r' rO : Res}
    {tk : List (ThreadId × Tgt)} (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m)
    (ho : FOwned (upd (ownOf (upd G 0 (.main r tk)) m) 0 r') rO m')
    (ht : m'.threads = m.threads) :
    Inv slotOf Done R (upd G 0 (.main r' tk)) m' := by
  have e : ownOf (upd G 0 (.main r' tk)) m' = upd (ownOf (upd G 0 (.main r tk)) m) 0 r' := by
    rw [ownOf_upd ht (joinedB_zero m)]
    funext w
    by_cases hw : w = 0
    · subst hw; simp [upd, Gh.res]
    · simp only [upd, hw, ↓reduceIte, ownOf]
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  refine ⟨⟨rO, by rw [e]; exact ho⟩, ht ▸ hi.t0, fun x hx => hi.spawner0 x (ht ▸ hx),
    fun u r₁ tgt A d hu => ?_, ?_, fun u hu => ?_, fun u r₁ tgt A hu => ?_⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      exact hi.tasks u r₁ tgt A d (by rw [upd_ne _ _ h0]; exact hu)
  · obtain ⟨r₀, tk₀, h0, hp⟩ := hi.main
    rw [upd_self] at h0; cases h0
    refine ⟨r', tk, upd_self _ _ _, ?_⟩
    rw [← upd_upd G 0 (.main r tk) (.main r' tk)]
    exact (hp.of_threads ht).upd_main
  · have := hi.outside u (ht ▸ hu)
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at this; cases this
    · rw [upd_ne _ _ h0] at this ⊢; exact this
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      rw [hjb]; exact hi.pend u r₁ tgt A (by rw [upd_ne _ _ h0]; exact hu)

/-- At a stop of `main` with the ghost value `.main r tk`, the invariant at its resumption is
again `main`'s context. -/
theorem Inv.resume {G₁ : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt)}
    (hg : G₁ 0 = .main r tk) (hi : Inv slotOf Done R G₁ m) : Inv slotOf Done R (upd G₁ 0 (.main r tk)) m := by
  rw [← hg, upd_same]; exact hi

/-- Every thread record is `main`'s: a task's handles are all consumed (`QKid`'s `joinedAll`). -/
theorem Inv.joinedAll_task {G : ThreadId → Gh Tgt} {m : Mem} {u : ThreadId} (hi : Inv slotOf Done R G m)
    (hu : 0 < u) : joinedAll u m :=
  fun r hr hs => absurd ((hi.spawner0 r hr).1.symm.trans hs) (Nat.ne_of_lt hu)

/-- With no pending future every handle of `main` is consumed (`run_safe`'s `joinedAll 0`). -/
theorem Inv.joinedAll_main {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) : joinedAll 0 m := by
  intro rec hr _
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  by_cases h0 : i = 0
  · subst h0
    have := hi.t0
    rw [Array.getElem?_eq_getElem hi'] at this
    simp [Option.some.inj this]
  · obtain ⟨r₀, tk, hm, hp⟩ := hi.main
    rw [upd_self] at hm; cases hm
    have := hp.2.1 i (Nat.pos_of_ne_zero h0) hi' (fun _ h => by cases h)
    simp [joinedB, h0, Array.getElem?_eq_getElem hi'] at this
    exact this

/-- A step that changes no block, atomic location, thread, clock or recorded access (a stop, a
cancelation request) keeps the invariant. -/
theorem Inv.keep {G : ThreadId → Gh Tgt} {m m' : Mem} (hi : Inv slotOf Done R G m)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint)
    (hx : m.Aux m' := by exact ⟨rfl, rfl, rfl, rfl⟩) : Inv slotOf Done R G m' := by
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  have hown : ownOf G m' = ownOf G m := by funext u; unfold ownOf; rw [hjb]
  obtain ⟨rO, ho⟩ := hi.own
  obtain ⟨r, tk, h0, hp⟩ := hi.main
  exact ⟨⟨rO, by rw [hown]; exact ho.keep hb ha ht hc hf hx⟩, ht ▸ hi.t0,
    fun x hx' => hi.spawner0 x (ht ▸ hx'), hi.tasks, ⟨r, tk, h0, hp.of_threads ht⟩,
    fun u hu => hi.outside u (ht ▸ hu), fun u r' tgt A hu => by rw [hjb]; exact hi.pend u r' tgt A hu⟩

/-- The thread that runs changes nothing of the invariant. -/
theorem Inv.current {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Done R G m) (t : ThreadId) :
    Inv slotOf Done R G { m with current := t } :=
  hi.keep rfl rfl rfl rfl rfl

/-- Cancelation requests are no resource: a change of them keeps the invariant. -/
theorem Inv.cancels {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Done R G m) (cs : Array ThreadId) :
    Inv slotOf Done R G { m with cancels := cs } :=
  hi.keep rfl rfl rfl rfl rfl

/-! ## Spawn and join: the table of pending futures -/

/-- **A spawn of `main`** (`Io.async`'s `Thread.fork`, after the stop where `main`'s ghost value
was `.main (r₁ ⋆ r₂) tk`): the task `c` gets `r₂`, a pending part of its target (`TaskA … false`),
`main` keeps `r₁`, and the table gets the entry `(c, tgt)`. -/
theorem Inv.spawn {G : ThreadId → Gh Tgt} {m m' : Mem} {r₁ r₂ : Res} {tk : List (ThreadId × Tgt)}
    {c : ThreadId} {tgt : Tgt} {A : Nat} (hi : Inv slotOf Done R G m)
    (hg : G 0 = .main ⟨r₁.heap ∪ r₂.heap, r₁.know.union r₂.know, r₁.gh.add r₂.gh⟩ tk)
    (hd : FHeap.Disjoint r₁.heap r₂.heap) (hT : TaskA slotOf Done R tgt A false r₂)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    Inv slotOf Done R
      (upd (upd G c (.task r₂ tgt A false)) 0 (.main r₁ ((c, tgt) :: tk))) m' := by
  obtain ⟨rfl, hth⟩ := fork_threads hf
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  have hc0 : m.threads.size ≠ 0 := Nat.ne_of_gt hsz
  obtain ⟨r₀, tk₀, h0, hp⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hl, hj, hn⟩ := hp
  obtain ⟨rO, ho⟩ := hi.own
  have hown : ownOf G m 0 = ⟨r₁.heap ∪ r₂.heap, r₁.know.union r₂.know, r₁.gh.add r₂.gh⟩ := by
    simp [ownOf, joinedB_zero, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by simpa using hsz) hown hd hf
  have hjc : joinedB m m.threads.size = false := by
    simp [joinedB]
  -- the table's old entries are threads below the new one
  have hlt : ∀ c' tgt', (c', tgt') ∈ tk → c' < m.threads.size := fun c' tgt' h =>
    (Array.getElem?_eq_some_iff.mp (hl c' tgt' h).2.1).1
  refine ⟨⟨rO, ?_⟩, ?_, fun x hx => ?_, fun u r tgt' A' d hu => ?_, ⟨r₁, _, upd_self _ _ _, ?_⟩,
    fun u hu => ?_, fun u r' tgt' A' hu => ?_⟩
  · have e : ownOf (upd (upd G m.threads.size (.task r₂ tgt A false)) 0
        (.main r₁ ((m.threads.size, tgt) :: tk))) m' =
        upd (upd (ownOf G m) 0 r₁) m.threads.size r₂ := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp [upd, joinedB_zero, Gh.res, Ne.symm hc0]
      · by_cases hc : u = m.threads.size
        · subst hc; simp [upd, h0, hjc, Gh.res]
        · simp [upd, h0, hc]
    rw [e]; exact ho'
  · rw [hth, Array.getElem?_push, if_neg (Ne.symm hc0)]; exact hi.t0
  · rw [hth] at hx
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hi.spawner0 x hx
    · exact ⟨rfl, rfl⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases hc : u = m.threads.size
      · subst hc; rw [upd_self] at hu; cases hu; exact ⟨hsz, hT⟩
      · rw [upd_ne _ _ hc] at hu; exact hi.tasks u r tgt' A' d hu
  · refine ⟨fun c' tgt' hm => ?_, fun u hu hus hnt => ?_, ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
        refine ⟨hsz, by rw [hth, Array.getElem?_push_size], r₂, A, false, ?_⟩
        rw [upd_ne _ _ hc0, upd_self]
      · obtain ⟨hc'0, hr, r', A', d', hg'⟩ := hl c' tgt' hm
        have hc' := hlt c' tgt' hm
        refine ⟨hc'0, by rw [hth, Array.getElem?_push, if_neg (Nat.ne_of_lt hc')]; exact hr,
          r', A', d', ?_⟩
        rw [upd_ne _ _ (Nat.ne_of_gt hc'0), upd_ne _ _ (Nat.ne_of_lt hc')]; exact hg'
    · rw [hjb]
      have hc : u ≠ m.threads.size := fun e => hnt tgt (by rw [e]; exact List.mem_cons_self ..)
      rw [hth, Array.size_push] at hus
      exact hj u hu (by omega) fun tgt' h => hnt tgt' (List.mem_cons_of_mem _ h)
    · refine List.nodup_cons.mpr ⟨fun h => ?_, hn⟩
      obtain ⟨⟨c', tgt'⟩, hm, e⟩ := List.mem_map.mp h
      exact absurd e (Nat.ne_of_lt (hlt c' tgt' hm))
  · rw [hth, Array.size_push] at hu
    have hu0 : u ≠ 0 := by omega
    have huc : u ≠ m.threads.size := by omega
    rw [upd_ne _ _ hu0, upd_ne _ _ huc]
    exact hi.outside u (by omega)
  · rw [hjb]
    by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases hc : u = m.threads.size
      · subst hc; exact hjc
      · rw [upd_ne _ _ hc] at hu; exact hi.pend u _ _ _ hu

/-- **A join of `main`** with the completed task `c` of its table (`Thread.join c` after the stop
where `main`'s ghost value was `.main r tk`): `main` gets the task's part `rc` (`TaskA … true`:
its result cells and the record's whole extent) with its own, and the entry leaves the table.
The task's ghost value stays (a joined thread owns nothing: `ownOf`). -/
theorem Inv.join {G : ThreadId → Gh Tgt} {m m' : Mem} {r rc : Res} {tk : List (ThreadId × Tgt)}
    {c : ThreadId} {tgt : Tgt} {A : Nat} (hi : Inv slotOf Done R G m)
    (hg : G 0 = .main r tk) (hgc : G c = .task rc tgt A true) (hm : (c, tgt) ∈ tk)
    (hsh : ∀ l, r.shared l = none)
    (hj : ((Thread.join c).run { m with current := 0 }).run = some (.ok ((), m'))) :
    Inv slotOf Done R (upd G 0 (.main (rsum r rc) (tk.filter (·.1 != c)))) m' ∧
      TaskA slotOf Done R tgt A true rc := by
  obtain ⟨r₀, tk₀, h0, hp⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hl, hjd, hn⟩ := hp
  obtain ⟨hc0, hrec, -⟩ := hl c tgt hm
  obtain ⟨-, hth⟩ := join_threads hrec hj
  obtain ⟨rO, ho⟩ := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  have hcs : c < m.threads.size := (Array.getElem?_eq_some_iff.mp hrec).1
  have hjc : joinedB m c = false := by simp [joinedB, hrec]
  have ho' := FOwned.join (ho.current 0) (by simpa using hsz) (Nat.ne_of_gt hc0) hj
    (fun l => .inl (by simp [ownOf, joinedB_zero, hg, Gh.res, hsh l]))
  have hjb : ∀ u, joinedB m' u = if u = c then true else joinedB m u := by
    intro u
    unfold joinedB
    rw [hth]
    by_cases hu : u = c
    · subst hu; rw [Array.getElem?_setIfInBounds_self_of_lt hcs]; simp [Nat.ne_of_gt hc0]
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hu)]; simp [hu]
  have hsz' : m'.threads.size = m.threads.size := by rw [hth, Array.size_setIfInBounds]
  have hc0' : c ≠ 0 := Nat.ne_of_gt hc0
  refine ⟨⟨⟨rO, ?_⟩, ?_, fun x hx => ?_, fun u r' tgt' A' d hu => ?_,
    ⟨rsum r rc, _, upd_self _ _ _, ?_⟩, fun u hu => ?_, fun u r' tgt' A' hu => ?_⟩,
    (hi.tasks c rc tgt A true hgc).2⟩
  · have e : ownOf (upd G 0 (.main (rsum r rc) (tk.filter (·.1 != c)))) m' =
        upd (upd (ownOf G m) c rnil) 0 (rsum (ownOf G m 0) (ownOf G m c)) := by
      funext u
      unfold ownOf
      rw [hjb]
      by_cases h0 : u = 0
      · subst h0
        simp [upd, Ne.symm hc0', joinedB_zero, hg, hgc, hjc, Gh.res]
      · by_cases hu : u = c
        · subst hu; simp [upd, h0]
        · simp [upd, h0, hu]
    rw [e]; exact ho'
  · rw [hth, Array.getElem?_setIfInBounds_ne hc0']; exact hi.t0
  · rw [hth] at hx
    obtain ⟨i, hx⟩ := Array.mem_iff_getElem?.mp hx
    by_cases hic : i = c
    · subst hic
      rw [Array.getElem?_setIfInBounds_self_of_lt hcs] at hx
      cases hx
      exact ⟨rfl, rfl⟩
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hic)] at hx
      exact hi.spawner0 _ (Array.mem_of_getElem? hx)
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; exact hi.tasks u r' tgt' A' d hu
  · refine ⟨fun c' tgt' hm' => ?_, fun u hu hus hnt => ?_,
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hn⟩
    · obtain ⟨hm', hne⟩ := List.mem_filter.mp hm'
      have hne : c' ≠ c := by simpa using hne
      obtain ⟨hc'0, hr', r'', A'', d'', hg'⟩ := hl c' tgt' hm'
      refine ⟨hc'0, by rw [hth, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]; exact hr',
        r'', A'', d'', ?_⟩
      rw [upd_ne _ _ (Nat.ne_of_gt hc'0)]; exact hg'
    · rw [hjb]
      by_cases huc : u = c
      · rw [if_pos huc]
      · rw [if_neg huc]
        rw [hsz'] at hus
        exact hjd u hu hus fun tgt' h => hnt tgt' (List.mem_filter.mpr ⟨h, by simpa using huc⟩)
  · rw [hsz'] at hu
    have hu0 : u ≠ 0 := by omega
    rw [upd_ne _ _ hu0]
    exact hi.outside u hu
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      rw [hjb, if_neg fun e => by subst e; rw [hgc] at hu; cases hu]
      exact hi.pend u _ _ _ hu

/-! ## Cancelation points -/

/-- A cancelation point acknowledges a request or does nothing, and throws nothing. -/
theorem takeCancel_cases {m m' : Mem} {c : Except ErrName Unit}
    (h : (Future.takeCancel.run m).run = some (.ok (c, m'))) :
    (c = .ok () ∨ c = .error "Canceled") ∧ ∃ cs, m' = { m with cancels := cs } := by
  unfold Future.takeCancel at h
  obtain ⟨a, m₁, hg, h₁⟩ := Proto.MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := Proto.MemM.get_ok hg
  split at h₁
  · obtain ⟨_, m₂, hs, h₂⟩ := Proto.MemM.bind_ok h₁
    have := Proto.MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := Proto.MemM.pure_ok h₂
    exact ⟨.inr rfl, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Proto.MemM.pure_ok h₁
    exact ⟨.inl rfl, _, rfl⟩

/-- The run of a cancelation point. -/
theorem takeCancel_run (m : Mem) :
    (Future.takeCancel.run m).run = some (.ok (if m.current ∈ m.cancels then
      (.error "Canceled", { m with cancels := m.cancels.erase m.current }) else (.ok (), m))) := by
  unfold Future.takeCancel
  by_cases hc : m.current ∈ m.cancels <;>
    simp [hc, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      StateT.set, MonadStateOf.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
      ExceptT.bind, ExceptT.bindCont]

theorem takeCancel_noErr {m : Mem} {e : Error}
    (h : (Future.takeCancel.run m).run = some (.error e)) : False := by
  rw [takeCancel_run] at h; simp at h

/-- **A task's start** (`run_safe`'s dispatch hypotheses): its ghost value is a pending task
of its target, whose record is at `slot`; it owns the record's undefined result bytes, the
record's extent and its capture, and the invariant is its context. -/
theorem task_start {tgt : Tgt} {g : Gh Tgt} (hg : (proto slotOf Cap Done R).init tgt g) {u : ThreadId}
    {G : ThreadId → Gh Tgt} {m : Mem} (hgu : G u = g) (hi : (proto slotOf Cap Done R).inv G m) :
    ∃ r A slot, g = .task r tgt A false ∧ slotOf tgt = some slot ∧
      Inv slotOf Done R (upd G u (.task r tgt A false)) m ∧
      ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt) r := by
  obtain ⟨r, A, rfl, slot, hs⟩ := hg
  obtain ⟨hsl, hp⟩ := sep_lift.mp hs
  exact ⟨r, A, slot, rfl, hsl, by rw [← hgu, upd_same]; exact hi, hp⟩

variable {σ : Type}

/-- **`Io.checkCancel` in thread `t`** (strict): a stop with `t`'s ghost value `g`, then the
cancelation point, which throws nothing: `error.Canceled` if a request was outstanding, else
nothing. The thread goes on with its ghost value (its part does not change). -/
theorem wp_checkCancel {t : ThreadId} {g : Gh Tgt} {io : Io} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {Q : Except ErrName Unit × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G t g) m)
    (hQ : ∀ c G₁ m₁ k, (c = .ok () ∨ c = .error "Canceled") → Inv slotOf Done R (upd G₁ t g) m₁ →
      m₁.current = t → Q (c, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP t ((checkCancelC io : CM Tgt σ (Except ErrName Unit)).run s) Q G m n := by
  unfold checkCancelC
  simp only [StateT.run_bind, StateT.run_lift]
  refine WP.bind (WP.bind (WP.map (WP.sync (fun k _ => ⟨g, hi, fun G₁ m₁ hg hi₁ _ =>
    WP.pure' ?_⟩))))
  refine WP.callMC (fun e he => (takeCancel_noErr he).elim) fun c m₂ ht => ?_
  obtain ⟨hc, cs, rfl⟩ := takeCancel_cases ht
  have hi₂ : Inv slotOf Done R (upd G₁ t g) m₁ := by rw [← hg, upd_same]; exact hi₁
  exact ⟨rfl, hQ c G₁ _ k hc ((hi₂.current t).cancels cs) rfl⟩

/-! ## `Io.async` -/

variable (α) in
/-- The record's bytes before the result, which `main` keeps after `Io.async`: the task's thread
id `c` (its 8 handle bytes), then the padding up to the result (undefined). -/
def headCells (slot : Ptr) (A : Nat) (c : ThreadId) : FAssn :=
  up (bytesAt slot A (Future.size α) .heap
    (writeBytes (Array.replicate (Future.resultOff α) .undef) 0 (Enc.encode c)))

theorem resultOff_le_size : Future.resultOff α ≤ Future.size α :=
  Nat.le_trans (Nat.le_add_right _ _) Future.resultOff_add_le_size

theorem size_pos : 0 < Future.size α := by
  have := Future.eight_le_resultOff (α := α); have := resultOff_le_size (α := α); omega

/-- A new record's bytes: the bytes before the result (`main`'s) and the result cells (the
task's, `resCells`). -/
theorem record_split {slot : Ptr} {A : Nat} {r : Res}
    (h : up (bytesAt slot A (Future.size α) .heap (Array.replicate (Future.size α) .undef)) r) :
    (up (bytesAt slot A (Future.size α) .heap (Array.replicate (Future.resultOff α) .undef)) ⋆
      resCells α slot A (resPending α)) r := by
  have hle := resultOff_le_size (α := α)
  have := up_sep ⟨bytesAt_split h.1 (k := Future.resultOff α) (by simpa using hle), h.2⟩
  have e1 : (Array.replicate (Future.size α) Byte.undef).extract 0 (Future.resultOff α) =
      Array.replicate (Future.resultOff α) .undef := by
    simpa using Future.extract_replicate (Future.size α) 0 (Future.resultOff α) (by omega)
  have e2 : (Array.replicate (Future.size α) Byte.undef).extract (Future.resultOff α) =
      resPending α := by
    apply Array.ext
    · simp [resPending, resLen]
    · intro i _ _; simp [resPending]
  rw [e1, e2] at this
  exact this

/-- **The runtime record** (`Future.slotAlloc`, in a thread): its bytes before the result
(`main`'s), its result cells (`resCells`, the task's), its whole extent and its address. -/
theorem slotAlloc_tt : FTTriple emp (Future.slotAlloc α) (fun slot =>
    FAssn.ex fun A : Nat => FAssn.ex fun b : BlockId =>
      ⟪slot.block = some b ∧ slot.off = 0 ∧ A % Future.align α = 0⟫ ⋆
        (up (bytesAt slot A (Future.size α) .heap (Array.replicate (Future.resultOff α) .undef)) ⋆
          (resCells α slot A (resPending α) ⋆ (bext b (Future.size α) .heap ⋆ known b A)))) := by
  have halp : 0 < Future.align α := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 8 _)
  refine (FTTriple.ofSeq (FTriple.alloc .heap (Future.size α) (Future.align α) halp size_pos
    (by decide) rfl) (ThreadLocal.alloc _ _ _)).eupd_post fun slot m r rF hh hp hfs => ?_
  obtain ⟨A, b, hp⟩ := hp
  obtain ⟨hφ, hp⟩ := sep_lift.mp hp
  obtain ⟨r', hh', hq⟩ := (known_of_bytesAt (S := Future.size α) (K := .heap) hφ.1
    (by simpa using size_pos (α := α))).frame m r rF hh hp hfs
  refine ⟨r', hh', A, b, sep_lift.mpr ⟨hφ, ?_⟩⟩
  obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hby, hkn⟩, hbx⟩ := hq
  have := sep_assoc ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, record_split hby, hkn⟩, hbx⟩
  exact sep_assoc (sep_mono_right (fun _ h => sep_comm h) this)

/-- **`Io.async`'s spawned outcome** in `main` (`asyncC`): the record (`slotAlloc_tt`), the
spawn, which gives the task its result cells, the record's extent and `C` (`Inv.spawn`), and the
store of the task's id into the record's first word, which `main` keeps. -/
theorem wp_asyncC {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt)} {M C : FAssn}
    {Q : Future α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (M ⋆ C) r) (hal : Future.align α % 8 = 0)
    (hslot : ∀ slot, slotOf (mk slot) = some slot) (hcap : ∀ slot r', C r' → Cap (mk slot) r')
    (hQ : ∀ slot A c G₁ m₁ k r₁,
      Inv slotOf Done R (upd G₁ 0 (.main r₁ ((c, mk slot) :: tk))) m₁ → m₁.current = 0 →
      (M ⋆ headCells α slot A c) r₁ → Q ({ task := some slot, result := none }, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((asyncC mk eager : CM Tgt σ (Future α)).run s) Q
      (upd G 0 (.main r tk)) m n := by
  obtain ⟨rO, ho⟩ := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  have hown : ownOf (upd G 0 (.main r tk)) m 0 = r := by simp [ownOf, joinedB_zero, Gh.res]
  unfold asyncC
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned ((slotAlloc_tt (α := α)).frameL (R := M ⋆ C)) ho hc
    (hc ▸ hsz) (by rw [hown]; exact sep_emp.mpr hr) fun slot m₁ r₁ _ ho₁ hq₁ hc₁ ht₁ => ?_)
  have hi₁ := Inv.mainStep hi ho₁ ht₁
  -- `main` keeps `M` and the bytes before the result; the task gets the rest and `C`
  obtain ⟨rMC, rA, hdA, rfl, hMC, A, b, hAB⟩ := hq₁
  obtain ⟨⟨hb, h0, hA⟩, hAB⟩ := sep_lift.mp hAB
  have hKT : ((M ⋆ up (bytesAt slot A (Future.size α) .heap
      (Array.replicate (Future.resultOff α) .undef))) ⋆ TaskStart α slotOf Cap (mk slot) A)
      ⟨rMC.heap ∪ rA.heap, rMC.know.union rA.know, rMC.gh.add rA.gh⟩ := by
    have hx := sep_assoc (show ((M ⋆ C) ⋆ _) _ from ⟨rMC, rA, hdA, rfl, hMC, hAB⟩)
    refine sep_mono_right (fun r' h => ?_) (sep_assoc' (sep_mono_right (fun _ h =>
      sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' h))) hx))
    refine ⟨slot, sep_lift.mpr ⟨hslot slot, sep_mono (fun _ h => sep_mono_right
      (fun _ h => ⟨b, sep_lift.mpr ⟨⟨hb, h0, hA⟩, h⟩⟩) h) (fun _ h => hcap slot _ h)
      (sep_comm h)⟩⟩
  obtain ⟨rK, rT, hdKT, e, hK, hS⟩ := hKT
  have hT : TaskA slotOf Done R (mk slot) A false rT := by
    obtain ⟨sl, hs⟩ := hS
    obtain ⟨hsl, hs⟩ := sep_lift.mp hs
    exact ⟨sl, sep_lift.mpr ⟨hsl, sep_mono_right (fun _ _ => trivial) hs⟩⟩
  rw [e] at hi₁
  refine WP.bind (WP.bind (WP.sync (fun k _ => ⟨.main _ tk, by rw [upd_upd]; exact hi₁,
    fun G₁ m₂ hg hi₂ _ => ?_⟩)))
  refine ⟨fun hp => ?_, Gh.task rT (mk slot) A false, ⟨rT, A, rfl, hS⟩, fun child m₃ hf => ?_⟩
  · rw [proto_spawnFails] at hp; cases hp
  have hi₃ := Inv.spawn hi₂ hg hdKT hT hf
  obtain ⟨-, hm₃⟩ := fork_eq hf
  have hc₃ : m₃.current = 0 := by rw [hm₃]
  obtain ⟨rO₃, ho₃⟩ := hi₃.own
  have hown₃ : ownOf (upd (upd G₁ child (Gh.task rT (mk slot) A false)) 0
      (Gh.main rK ((child, mk slot) :: tk))) m₃ 0 = rK := by simp [ownOf, joinedB_zero, Gh.res]
  have hsz₃ : 0 < m₃.threads.size := (Array.getElem?_eq_some_iff.mp hi₃.t0).1
  -- the spawner writes the task's id into the record
  have h8 : (Enc.encode child).size = 8 := LawfulEnc.size_encode child
  have hro := Future.eight_le_resultOff (α := α)
  have hst := (FTTotalTriple.ofSeq (FTotalTriple.store_bytesAt (q := slot) (k := 0) (al := 8)
    (A := A) (S := Future.size α) (K := .heap)
    (bs := Array.replicate (Future.resultOff α) .undef) child (by omega)
    (by simp only [h8, Array.size_replicate]; omega)
    (by rw [h0]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal)
      (Nat.dvd_of_mod_eq_zero hA)))
    (by decide))
    (ThreadLocal.store (by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero, h8]
      exact fun b hb r hp x h1 h2 => OwnsPtr.bytesAt b hb r hp x h1
        (by simp only [Array.size_replicate]; omega)))).1
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero] at hst
  dsimp only
  refine WP.pure' ?_
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned (hst.frameL (R := M)) ho₃ hc₃ (hc₃ ▸ hsz₃)
    (by rw [hown₃]; exact hK) fun _ m₄ r₄ _ ho₄ hq₄ hc₄ ht₄ => WP.pure' ?_)
  exact hQ slot A child _ m₄ k r₄ (Inv.mainStep hi₃ ho₄ ht₄) hc₄ hq₄

/-- **`Io.async` in `main`** (strict, `available` environments), for every client: the
environment's choice (`SyncOp.asyncChoice`) runs the task in `main` (`heager`: `main` proves
the task's body as a call, and gets a consumed future), or spawns it (`wp_asyncC`: `main` keeps
`M` and the record's bytes before the result, the task gets the result cells, the record's
extent and `C`, and the table gets the task). -/
theorem wp_async {policy : SpawnPolicy} {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt)}
    {M C : FAssn} {Q : Future α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hr : (M ⋆ C) r)
    (hal : Future.align α % 8 = 0)
    (hslot : ∀ slot, slotOf (mk slot) = some slot) (hcap : ∀ slot r', C r' → Cap (mk slot) r')
    (hQ : ∀ slot A c G₁ m₁ k r₁,
      Inv slotOf Done R (upd G₁ 0 (.main r₁ ((c, mk slot) :: tk))) m₁ → m₁.current = 0 →
      (M ⋆ headCells α slot A c) r₁ → Q ({ task := some slot, result := none }, s) G₁ m₁ k)
    (heager : ∀ G₁ m₁ k, Inv slotOf Done R (upd G₁ 0 (.main r tk)) m₁ → m₁.current = 0 →
      (proto slotOf Cap Done R).WP 0 eager
        (fun v G₂ m₂ d => Q ({ task := none, result := some v }, s) G₂ m₂ d)
        (upd G₁ 0 (.main r tk)) m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((asyncWithPolicyC policy mk eager : CM Tgt σ (Future α)).run s)
      Q (upd G 0 (.main r tk)) m n := by
  refine FutureProto.wp_asyncWithPolicyC fun k _ => ⟨.main r tk, by rw [upd_upd]; exact hi,
    fun G₁ m₁ hg hi₁ c _ => ?_⟩
  have e : G₁ = upd G₁ 0 (.main r tk) := by rw [← hg, upd_same]
  have hi₂ : Inv slotOf Done R (upd G₁ 0 (.main r tk)) { m₁ with current := 0 } :=
    e ▸ hi₁.current 0
  rw [e]
  unfold asyncOutcomeC
  split
  · exact FutureProto.wp_asyncEagerC (heager G₁ _ k hi₂ rfl)
  · exact wp_asyncC hi₂ rfl hr hal hslot hcap hQ

end FutureS
end Full
end Zig
