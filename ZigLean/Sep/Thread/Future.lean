import ZigLean.Conc.FutureLemmas
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Mem.Arr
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
  /-- `main`: it owns `r`; its pending futures are the tasks `(c, tgt, A)` of `tbl` (thread `c`,
  spawn target `tgt`, record address `A`); `w`: the task whose handle it consumed, for which it
  waits. -/
  | main (r : Res) (tbl : List (ThreadId × Tgt × Nat)) (w : Option ThreadId := none)
  /-- A task of the spawn target `tgt`, whose record is at address `A`: it owns `r`; `done`: it
  wrote its result. -/
  | task (r : Res) (tgt : Tgt) (A : Nat) (done : Bool)

variable {Tgt α : Type} [Enc α]

/-- The resource that a thread owns. -/
def Gh.res : Gh Tgt → Res
  | .main r _ _ | .task r _ _ _ => r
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

/-- The threads after `main`'s table `tbl` of pending futures: each task `(c, tgt, A)` of the
table is a live thread of `main` with that target and record address, listed once, whose handle is
open unless `main` waits for it (`w`); every other spawned thread has been joined. (The address is
`main`'s record of it: `main` keeps the record's first bytes at it, the task its result cells, and
the join puts the two together.) -/
def Pending (G : ThreadId → Gh Tgt) (m : Mem) (tbl : List (ThreadId × Tgt × Nat))
    (w : Option ThreadId := none) : Prop :=
  (∀ c tgt A, (c, tgt, A) ∈ tbl → 0 < c ∧ m.threads[c]? =
      some { spawner := 0, joined := false, joiner := if w = some c then some 0 else none } ∧
    ∃ r d, G c = .task r tgt A d) ∧
  (∀ u, 0 < u → u < m.threads.size → (∀ tgt A, (u, tgt, A) ∉ tbl) → joinedB m u = true) ∧
  (tbl.map Prod.fst).Nodup

/-- The invariant (module doc). The threads' parts are everything (the rest is `rnil`), so a block
that no part frees stays visible: `Inv.freed`. -/
structure Inv (G : ThreadId → Gh Tgt) (m : Mem) : Prop where
  own : FOwned (ownOf G m) rnil m
  t0 : m.threads[0]? = some { spawner := 0, joined := true }
  tasks : ∀ u r tgt A d, G u = .task r tgt A d → 0 < u ∧ TaskA slotOf Done R tgt A d r
  main : ∃ r tk w, G 0 = .main r tk w ∧ Pending G m tk w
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

/-- `main`'s part is the one of its ghost value. -/
theorem ownOf_main {G : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt × Nat)} :
    ownOf (upd G 0 (.main r tk)) m 0 = r := by
  simp [ownOf, joinedB_zero, Gh.res]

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
    {tk : List (ThreadId × Tgt × Nat)} {w : Option ThreadId} (ht : m'.threads = m.threads)
    (h : Pending G m tk w) : Pending G m' tk w := by
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  obtain ⟨hl, hj, hn⟩ := h
  exact ⟨fun c tgt A hc => by rw [ht]; exact hl c tgt A hc,
    fun u hu hs hn' => by rw [hjb]; exact hj u hu (ht ▸ hs) hn', hn⟩

/-- `Pending` reads the ghost values of the tasks in the table only: a change of `main`'s
keeps it. -/
theorem Pending.upd_main {G : ThreadId → Gh Tgt} {m : Mem} {tk : List (ThreadId × Tgt × Nat)}
    {w : Option ThreadId} {g : Gh Tgt} (h : Pending G m tk w) : Pending (upd G 0 g) m tk w := by
  obtain ⟨hl, hj, hn⟩ := h
  refine ⟨fun c tgt A hc => ?_, hj, hn⟩
  obtain ⟨hc0, hr, r, d, hg⟩ := hl c tgt A hc
  exact ⟨hc0, hr, r, d, by rw [upd_ne _ _ (Nat.ne_of_gt hc0)]; exact hg⟩

/-- **A `MemM` step of `main`** that keeps the threads (`WP.liftMem_fowned`'s continuation):
`main`'s new part `r'` with the same pending futures, the invariant at `main`'s next stop. -/
theorem Inv.mainStep {G : ThreadId → Gh Tgt} {m m' : Mem} {r r' : Res}
    {tk : List (ThreadId × Tgt × Nat)} (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m)
    (ho : FOwned (upd (ownOf (upd G 0 (.main r tk)) m) 0 r') rnil m')
    (ht : m'.threads = m.threads) :
    Inv slotOf Done R (upd G 0 (.main r' tk)) m' := by
  have e : ownOf (upd G 0 (.main r' tk)) m' = upd (ownOf (upd G 0 (.main r tk)) m) 0 r' := by
    rw [ownOf_upd ht (joinedB_zero m)]
    funext w
    by_cases hw : w = 0
    · subst hw; simp [upd, Gh.res]
    · simp only [upd, hw, ↓reduceIte, ownOf]
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  refine ⟨by rw [e]; exact ho, ht ▸ hi.t0,
    fun u r₁ tgt A d hu => ?_, ?_, fun u hu => ?_, fun u r₁ tgt A hu => ?_⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      exact hi.tasks u r₁ tgt A d (by rw [upd_ne _ _ h0]; exact hu)
  · obtain ⟨r₀, tk₀, _, h0, hp⟩ := hi.main
    rw [upd_self] at h0; cases h0
    refine ⟨r', tk, _, upd_self _ _ _, ?_⟩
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

/-- **The start**: `main` alone, with its part `r` and no pending future. -/
theorem Inv.init {m : Mem} {r : Res} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (ht : m.threads = #[{ spawner := 0, joined := true }]) :
    Inv slotOf Done R (upd (fun _ => (Gh.none : Gh Tgt)) 0 (.main r [])) m := by
  have e : ownOf (upd (fun _ => (Gh.none : Gh Tgt)) 0 (.main r [])) m = upd (fun _ => rnil) 0 r := by
    funext u
    by_cases h0 : u = 0
    · subst h0; simp [ownOf, joinedB_zero, Gh.res]
    · simp only [ownOf, upd, h0, ↓reduceIte, Gh.res]; split <;> rfl
  refine ⟨by rw [e]; exact ho, by rw [ht]; rfl, fun u r' tgt A d hu => ?_,
    ⟨r, [], _, upd_self _ _ _, fun _ _ _ h => (by cases h), fun u hu hus _ => ?_, List.nodup_nil⟩,
    fun u hu => ?_, fun u r' tgt A hu => ?_⟩
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; cases hu
  · rw [ht] at hus; simp at hus; omega
  · rw [ht] at hu; simp at hu
    rw [upd_ne _ _ (show u ≠ 0 by omega)]
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; cases hu

/-- At a stop of `main` with the ghost value `.main r tk`, the invariant at its resumption is
again `main`'s context. -/
theorem Inv.resume {G₁ : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    (hg : G₁ 0 = .main r tk) (hi : Inv slotOf Done R G₁ m) : Inv slotOf Done R (upd G₁ 0 (.main r tk)) m := by
  rw [← hg, upd_same]; exact hi

/-- With no pending future every thread is joined (`run_safe`'s `allConsumed`). -/
theorem Inv.allConsumed_main {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) : allConsumed m := by
  intro rec hr
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  by_cases h0 : i = 0
  · subst h0
    have := hi.t0
    rw [Array.getElem?_eq_getElem hi'] at this
    simp [Option.some.inj this]
  · obtain ⟨r₀, tk, _, hm, hp⟩ := hi.main
    rw [upd_self] at hm; cases hm
    have := hp.2.1 i (Nat.pos_of_ne_zero h0) hi' (fun _ _ h => by cases h)
    simpa [joinedB, h0, Array.getElem?_eq_getElem hi'] using this

/-- No live byte is left. -/
def Freed (m : Mem) : Prop := m.heap = Heap.empty

/-- **`main`'s end frees everything**: with no pending future every task is joined and gave its
part back, so when `main`'s own part owns no byte (it may hold ghost state, as an environment
fragment) no byte is live. -/
theorem Inv.freed_of {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) (he : r.owned = Heap.empty) : Freed m := by
  refine hi.own.heap_empty (fun u hu => ?_) (Res.owned_eq_empty rfl)
  by_cases h0 : u = 0
  · subst h0
    simp only [ownOf, joinedB_zero, Bool.false_eq_true, ↓reduceIte, upd_self, Gh.res]
    exact he
  · obtain ⟨r₀, tk, _, hm, hp⟩ := hi.main
    rw [upd_self] at hm; cases hm
    have hj := hp.2.1 u (Nat.pos_of_ne_zero h0) hu (fun _ _ h => by cases h)
    simp only [ownOf, hj, ↓reduceIte]
    exact Res.owned_eq_empty rfl

/-- `Inv.freed_of` for an empty part. -/
theorem Inv.freed {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) (he : FAssn.emp r) : Freed m :=
  hi.freed_of (Res.owned_eq_empty he.1 (by rw [he.2.2]; rfl))

/-- A step that changes no block, atomic location, thread, clock or recorded access (a stop, a
cancelation request) keeps the invariant. -/
theorem Inv.keep {G : ThreadId → Gh Tgt} {m m' : Mem} (hi : Inv slotOf Done R G m)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint)
    (hx : m.Aux m' := by exact ⟨rfl, rfl, rfl, rfl⟩) : Inv slotOf Done R G m' := by
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  have hown : ownOf G m' = ownOf G m := by funext u; unfold ownOf; rw [hjb]
  have ho := hi.own
  obtain ⟨r, tk, w, h0, hp⟩ := hi.main
  exact ⟨by rw [hown]; exact ho.keep hb ha ht hc hf hx, ht ▸ hi.t0,
    hi.tasks, ⟨r, tk, w, h0, hp.of_threads ht⟩,
    fun u hu => hi.outside u (ht ▸ hu), fun u r' tgt A hu => by rw [hjb]; exact hi.pend u r' tgt A hu⟩

/-- The thread that runs changes nothing of the invariant. -/
theorem Inv.current {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Done R G m) (t : ThreadId) :
    Inv slotOf Done R G { m with current := t } :=
  hi.keep rfl rfl rfl rfl rfl

/-- Cancelation requests are no resource, nor is the SC order: a change of them keeps the
invariant. -/
theorem Inv.cancels {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Done R G m)
    (so cs : Array ThreadId) : Inv slotOf Done R G { m with scOff := so, cancels := cs } :=
  hi.keep rfl rfl rfl rfl rfl

instance : (proto slotOf Cap Done R).ErrnoStable := .of_fowned fun _ _ _ _ _ hi ho =>
  ⟨ho _ _ hi.own, hi.t0, hi.tasks, hi.main, hi.outside, hi.pend⟩

/-! ## Spawn and join: the table of pending futures -/

/-- **A spawn of `main`** (`Io.async`'s `Thread.fork`, after the stop where `main`'s ghost value
was `.main (r₁ ⋆ r₂) tk`): the task `c` gets `r₂`, a pending part of its target (`TaskA … false`),
`main` keeps `r₁`, and the table gets the entry `(c, tgt, A)`. -/
theorem Inv.spawn {G : ThreadId → Gh Tgt} {m m' : Mem} {r₁ r₂ : Res} {tk : List (ThreadId × Tgt × Nat)}
    {c : ThreadId} {tgt : Tgt} {A : Nat} (hi : Inv slotOf Done R G m)
    (hg : G 0 = .main ⟨r₁.heap ∪ r₂.heap, r₁.know.union r₂.know, r₁.gh.add r₂.gh⟩ tk)
    (hd : FHeap.Disjoint r₁.heap r₂.heap) (hT : TaskA slotOf Done R tgt A false r₂)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    Inv slotOf Done R
      (upd (upd G c (.task r₂ tgt A false)) 0 (.main r₁ ((c, tgt, A) :: tk))) m' := by
  obtain ⟨rfl, hth⟩ := fork_threads hf
  have hjb : joinedB m' = joinedB m := joinedB_fork hf
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  have hc0 : m.threads.size ≠ 0 := Nat.ne_of_gt hsz
  obtain ⟨r₀, tk₀, _, h0, hp⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hl, hj, hn⟩ := hp
  have ho := hi.own
  have hown : ownOf G m 0 = ⟨r₁.heap ∪ r₂.heap, r₁.know.union r₂.know, r₁.gh.add r₂.gh⟩ := by
    simp [ownOf, joinedB_zero, hg, Gh.res]
  have ho' := FOwned.fork (ho.current 0) (by simpa using hsz) hown hd hf
  have hjc : joinedB m m.threads.size = false := by
    simp [joinedB]
  -- the table's old entries are threads below the new one
  have hlt : ∀ c' tgt' A', (c', tgt', A') ∈ tk → c' < m.threads.size := fun c' tgt' A' h =>
    (Array.getElem?_eq_some_iff.mp (hl c' tgt' A' h).2.1).1
  refine ⟨?_, ?_, fun u r tgt' A' d hu => ?_, ⟨r₁, _, _, upd_self _ _ _, ?_⟩,
    fun u hu => ?_, fun u r' tgt' A' hu => ?_⟩
  · have e : ownOf (upd (upd G m.threads.size (.task r₂ tgt A false)) 0
        (.main r₁ ((m.threads.size, tgt, A) :: tk))) m' =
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
  · rw [hth, Array.getElem?_push, ite_eq_right (Ne.symm hc0)]; exact hi.t0
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      by_cases hc : u = m.threads.size
      · subst hc; rw [upd_self] at hu; cases hu; exact ⟨hsz, hT⟩
      · rw [upd_ne _ _ hc] at hu; exact hi.tasks u r tgt' A' d hu
  · refine ⟨fun c' tgt' A' hm => ?_, fun u hu hus hnt => ?_, ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
        refine ⟨hsz, by rw [hth, Array.getElem?_push_size]; rfl, r₂, false, ?_⟩
        rw [upd_ne _ _ hc0, upd_self]
      · obtain ⟨hc'0, hr, r', d', hg'⟩ := hl c' tgt' A' hm
        have hc' := hlt c' tgt' A' hm
        refine ⟨hc'0, by rw [hth, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hc')]; exact hr,
          r', d', ?_⟩
        rw [upd_ne _ _ (Nat.ne_of_gt hc'0), upd_ne _ _ (Nat.ne_of_lt hc')]; exact hg'
    · rw [hjb]
      have hc : u ≠ m.threads.size := fun e => hnt tgt A (by rw [e]; exact List.mem_cons_self ..)
      rw [hth, Array.size_push] at hus
      exact hj u hu (by omega) fun tgt' A' h => hnt tgt' A' (List.mem_cons_of_mem _ h)
    · refine List.nodup_cons.mpr ⟨fun h => ?_, hn⟩
      obtain ⟨⟨c', tgt', A'⟩, hm, e⟩ := List.mem_map.mp h
      exact absurd e (Nat.ne_of_lt (hlt c' tgt' A' hm))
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

/-- **A join call of `main`** (`Thread.claim`) for the task `c` of its table: `main` waits for it. -/
theorem Inv.claim {G : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {c : ThreadId} {tgt : Tgt} {A : Nat} (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m)
    (hc : m.current = 0) (hm : (c, tgt, A) ∈ tk) :
    ∃ hr : m.threads[c]? = some { spawner := 0, joined := false },
      c ≠ 0 ∧ Inv slotOf Done R (upd G 0 (.main r tk (some c)))
        (m.claimed c { spawner := 0, joined := false }) := by
  obtain ⟨r₀, tk₀, _, h0, hp⟩ := hi.main
  rw [upd_self] at h0; cases h0
  obtain ⟨hl, hjd, hn⟩ := hp
  obtain ⟨hc0, hrec, -⟩ := hl c tgt A hm
  have hrec : m.threads[c]? = some { spawner := 0, joined := false } := hrec
  have hne : c ≠ 0 := Nat.ne_of_gt hc0
  have hsz : (m.claimed c { spawner := 0, joined := false }).threads.size = m.threads.size := by simp
  have hjb := joinedB_claimed hrec
  have hold : ∀ {u : ThreadId}, u ≠ c →
      (m.claimed c { spawner := 0, joined := false }).threads[u]? = m.threads[u]? := claimed_ne
  have hst : ∀ {u : ThreadId} {g : Gh Tgt}, u ≠ 0 → upd G 0 (.main r tk (some c)) u = g →
      upd G 0 (.main r tk) u = g := fun h hg => by rw [upd_ne _ _ h] at hg ⊢; exact hg
  refine ⟨hrec, hne, ?_, by rw [hold (Ne.symm hne)]; exact hi.t0,
    fun u r' tgt' A' d hu => ?_, ⟨r, tk, some c, upd_self _ _ _, fun c' tgt' A' hm' => ?_,
      fun u hu hus hnt => by rw [hjb]; exact hjd u hu (hsz ▸ hus) hnt, hn⟩,
    fun u hu => ?_, fun u r' tgt' A' hu => ?_⟩
  · have e : ownOf (upd G 0 (.main r tk (some c))) (m.claimed c { spawner := 0, joined := false }) =
        ownOf (upd G 0 (.main r tk)) m := by
      funext u; unfold ownOf; rw [hjb]
      by_cases h0 : u = 0
      · subst h0; simp only [upd_self, Gh.res]
      · rw [upd_ne _ _ h0, upd_ne _ _ h0]
    rw [e]; exact hi.own.setThread _ _
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · exact hi.tasks u r' tgt' A' d (hst h0 hu)
  · obtain ⟨hc'0, hr', r'', d'', hg'⟩ := hl c' tgt' A' hm'
    refine ⟨hc'0, ?_, r'', d'', by rw [upd_ne _ _ (Nat.ne_of_gt hc'0)] at hg' ⊢; exact hg'⟩
    by_cases hcc : c' = c
    · subst hcc; rw [claimed_rec hrec, hc, ite_eq_left rfl]
    · rw [hold hcc, ite_eq_right fun e => hcc (Option.some.inj e).symm]; exact hr'
  · have h := hi.outside u (hsz ▸ hu)
    have h0 : u ≠ 0 := fun e => by subst e; rw [upd_self] at h; cases h
    rw [upd_ne _ _ h0] at h ⊢; exact h
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [hjb]; exact hi.pend u r' tgt' A' (hst h0 hu)

/-- **A join of `main`** with the completed task `c` of its table (`Thread.join c` after the stop
where `main`'s ghost value was `.main r tk (some c)`): `main` gets the task's part `rc` (`TaskA … true`:
its result cells and the record's whole extent) with its own, and the entry leaves the table.
The task's ghost value stays (a joined thread owns nothing: `ownOf`). -/
theorem Inv.join {G : ThreadId → Gh Tgt} {m m' : Mem} {r rc : Res} {tk : List (ThreadId × Tgt × Nat)}
    {c : ThreadId} {tgt : Tgt} {A : Nat} (hi : Inv slotOf Done R G m)
    (hg : G 0 = .main r tk (some c)) (hgc : G c = .task rc tgt A true) (hm : (c, tgt, A) ∈ tk)
    (hsh : ∀ l, r.shared l = none)
    (hj : ((Thread.join c).run { m with current := 0 }).run = some (.ok ((), m'))) :
    Inv slotOf Done R (upd G 0 (.main (rsum r rc) (tk.filter (·.1 != c)))) m' ∧
      TaskA slotOf Done R tgt A true rc := by
  obtain ⟨r₀, tk₀, _, h0, hp⟩ := hi.main
  rw [hg] at h0; cases h0
  obtain ⟨hl, hjd, hn⟩ := hp
  obtain ⟨hc0, hrec, -⟩ := hl c tgt A hm
  rw [ite_eq_left rfl] at hrec
  obtain ⟨-, hth⟩ := join_threads hrec hj
  have ho := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  have hcs : c < m.threads.size := (Array.getElem?_eq_some_iff.mp hrec).1
  have hjc : joinedB m c = false := by simp [joinedB, hrec]
  have ho' := FOwned.join (ho.current 0) (by simpa using hsz) (Nat.ne_of_gt hc0) hj
    (.none fun l => .inl (by simp [ownOf, joinedB_zero, hg, Gh.res, hsh l]))
  have hjb : ∀ u, joinedB m' u = if u = c then true else joinedB m u := by
    intro u
    unfold joinedB
    rw [hth]
    by_cases hu : u = c
    · subst hu; rw [Array.getElem?_setIfInBounds_self_of_lt hcs]; simp [Nat.ne_of_gt hc0]
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hu)]; simp [hu]
  have hsz' : m'.threads.size = m.threads.size := by rw [hth, Array.size_setIfInBounds]
  have hc0' : c ≠ 0 := Nat.ne_of_gt hc0
  refine ⟨⟨?_, ?_, fun u r' tgt' A' d hu => ?_,
    ⟨rsum r rc, _, _, upd_self _ _ _, ?_⟩, fun u hu => ?_, fun u r' tgt' A' hu => ?_⟩,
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
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu; exact hi.tasks u r' tgt' A' d hu
  · refine ⟨fun c' tgt' A'' hm' => ?_, fun u hu hus hnt => ?_,
      List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hn⟩
    · obtain ⟨hm', hne⟩ := List.mem_filter.mp hm'
      have hne : c' ≠ c := by simpa using hne
      obtain ⟨hc'0, hr', r'', d'', hg'⟩ := hl c' tgt' A'' hm'
      rw [ite_eq_right fun e => hne (Option.some.inj e).symm] at hr'
      refine ⟨hc'0, by rw [hth, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]; exact hr',
        r'', d'', ?_⟩
      rw [upd_ne _ _ (Nat.ne_of_gt hc'0)]; exact hg'
    · rw [hjb]
      by_cases huc : u = c
      · rw [ite_eq_left huc]
      · rw [ite_eq_right huc]
        rw [hsz'] at hus
        exact hjd u hu hus fun tgt' A' h =>
          hnt tgt' A' (List.mem_filter.mpr ⟨h, by simpa using huc⟩)
  · rw [hsz'] at hu
    have hu0 : u ≠ 0 := by omega
    rw [upd_ne _ _ hu0]
    exact hi.outside u hu
  · by_cases h0 : u = 0
    · subst h0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ h0] at hu
      rw [hjb, ite_eq_right fun e => by subst e; rw [hgc] at hu; cases hu]
      exact hi.pend u _ _ _ hu

/-! ## Cancelation points -/

/-- A cancelation point acknowledges a request or does nothing, and throws nothing. -/
theorem takeCancel_cases {m m' : Mem} {c : Except ErrName Unit}
    (h : (Future.takeCancel.run m).run = some (.ok (c, m'))) :
    (c = .ok () ∨ c = .error "Canceled") ∧ ∃ so cs, m' = { m with scOff := so, cancels := cs } := by
  unfold Future.takeCancel at h
  obtain ⟨a, m₁, hg, h₁⟩ := Proto.MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := Proto.MemM.get_ok hg
  split at h₁
  · obtain ⟨_, m₂, hs, h₂⟩ := Proto.MemM.bind_ok h₁
    have := Proto.MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := Proto.MemM.pure_ok h₂
    exact ⟨.inr rfl, _, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Proto.MemM.pure_ok h₁
    exact ⟨.inl rfl, _, _, rfl⟩

/-- The run of a cancelation point. -/
theorem takeCancel_run (m : Mem) :
    (Future.takeCancel.run m).run = some (.ok (if m.current ∈ m.cancels then
      (.error "Canceled",
        { m with scOff := m.scOffIf true, cancels := m.cancels.erase m.current }) else (.ok (), m))) := by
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
  obtain ⟨hc, so, cs, rfl⟩ := takeCancel_cases ht
  have hi₂ : Inv slotOf Done R (upd G₁ t g) m₁ := by rw [← hg, upd_same]; exact hi₁
  exact ⟨rfl, hQ c G₁ _ k hc ((hi₂.current t).cancels so cs) rfl⟩

/-! ## `Io.async` -/

variable (α) in
/-- The record's bytes before the result: the task's thread id `c` (its 8 handle bytes), then
the padding up to the result (undefined). -/
abbrev headBytes (c : ThreadId) : Array Byte :=
  writeBytes (Array.replicate (Future.resultOff α) .undef) 0 (Enc.encode c)

variable (α) in
/-- The record's bytes before the result, which `main` keeps after `Io.async` (`headBytes`), at
the record's start, whose address is aligned. -/
def headCells (slot : Ptr) (A : Nat) (c : ThreadId) : FAssn :=
  ⟪slot.off = 0 ∧ A % Future.align α = 0⟫ ⋆ up (bytesAt slot A (Future.size α) .heap
    (headBytes α c))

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
  obtain ⟨⟨hpb, h0, -, hA⟩, hp⟩ := sep_lift.mp hp
  obtain ⟨r', hh', hq⟩ := (known_of_bytesAt (S := Future.size α) (K := .heap) hpb
    (by simpa using size_pos (α := α))).frame m r rF hh hp hfs
  refine ⟨r', hh', A, b, sep_lift.mpr ⟨⟨hpb, h0, hA⟩, ?_⟩⟩
  obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hby, hkn⟩, hbx⟩ := hq
  have := sep_assoc ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, record_split hby, hkn⟩, hbx⟩
  exact sep_assoc (sep_mono_right (fun _ h => sep_comm h) this)

/-- **`Io.async`'s spawned outcome** in `main` (`asyncC`): the record (`slotAlloc_tt`), the
spawn, which gives the task its result cells, the record's extent and `C` (`Inv.spawn`), and the
store of the task's id into the record's first word, which `main` keeps. -/
theorem wp_asyncC {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M C : FAssn}
    {Q : Future α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : (M ⋆ C) r) (hal : Future.align α % 8 = 0)
    (hslot : ∀ slot, slotOf (mk slot) = some slot) (hcap : ∀ slot r', C r' → Cap (mk slot) r')
    (hQ : ∀ slot A c G₁ m₁ k r₁,
      Inv slotOf Done R (upd G₁ 0 (.main r₁ ((c, mk slot, A) :: tk))) m₁ → m₁.current = 0 →
      (M ⋆ headCells α slot A c) r₁ → Q ({ task := some slot, result := none }, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((asyncC mk eager : CM Tgt σ (Future α)).run s) Q
      (upd G 0 (.main r tk)) m n := by
  have ho := hi.own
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
  refine WP.bind (WP.bind (WP.syncErrno (fun k _ => ⟨.main _ tk, by rw [upd_upd]; exact hi₁,
    fun G₁ m₂ hg hi₂ _ => ?_⟩)))
  refine ⟨fun hp => ?_, Gh.task rT (mk slot) A false, ⟨rT, A, rfl, hS⟩, fun child m₃ hf => ?_⟩
  · rw [proto_spawnFails] at hp; cases hp
  have hi₃ := Inv.spawn hi₂ hg hdKT hT hf
  obtain ⟨-, hm₃⟩ := fork_eq hf
  have hc₃ : m₃.current = 0 := by rw [hm₃]
  have ho₃ := hi₃.own
  have hown₃ : ownOf (upd (upd G₁ child (Gh.task rT (mk slot) A false)) 0
      (Gh.main rK ((child, mk slot, A) :: tk))) m₃ 0 = rK := by
    simp [ownOf, joinedB_zero, Gh.res]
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
  exact hQ slot A child _ m₄ k r₄ (Inv.mainStep hi₃ ho₄ ht₄) hc₄
    (sep_mono_right (fun _ h => sep_lift.mpr ⟨⟨h0, hA⟩, h⟩) hq₄)

/-- **`Io.async` in `main`** (strict, `available` environments), for every client: the
environment's choice (`SyncOp.asyncChoice`) runs the task in `main` (`heager`: `main` proves
the task's body as a call, and gets a consumed future), or spawns it (`wp_asyncC`: `main` keeps
`M` and the record's bytes before the result, the task gets the result cells, the record's
extent and `C`, and the table gets the task). -/
theorem wp_async_from {policy : SpawnPolicy} {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M C : FAssn} {Q : Future α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hr : (M ⋆ C) r)
    (hal : Future.align α % 8 = 0)
    (hslot : ∀ slot, slotOf (mk slot) = some slot) (hcap : ∀ slot r', C r' → Cap (mk slot) r')
    (hQ : ∀ slot A c G₁ m₁ k r₁,
      Inv slotOf Done R (upd G₁ 0 (.main r₁ ((c, mk slot, A) :: tk))) m₁ → m₁.current = 0 →
      (M ⋆ headCells α slot A c) r₁ → Q ({ task := some slot, result := none }, s) G₁ m₁ k)
    (heager : ∀ G₁ m₁ k, Inv slotOf Done R (upd G₁ 0 (.main r tk)) m₁ → m₁.current = 0 →
      (proto slotOf Cap Done R).WP 0 eager
        (fun v G₂ m₂ d => Q ({ task := none, result := some v }, s) G₂ m₂ d)
        (upd G₁ 0 (.main r tk)) m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((asyncWithPolicyC policy mk eager : CM Tgt σ (Future α)).run s)
      Q G m n := by
  refine FutureProto.wp_asyncWithPolicyC fun k _ => ⟨.main r tk, hi,
    fun G₁ m₁ hg hi₁ c _ => ?_⟩
  have e : G₁ = upd G₁ 0 (.main r tk) := by rw [← hg, upd_same]
  have hi₂ : Inv slotOf Done R (upd G₁ 0 (.main r tk)) { m₁ with current := 0 } :=
    e ▸ hi₁.current 0
  rw [e]
  unfold asyncOutcomeC
  split
  · exact FutureProto.wp_asyncEagerC (heager G₁ _ k hi₂ rfl)
  · exact wp_asyncC hi₂ rfl hr hal hslot hcap hQ

/-- Specialization of `wp_async_from` at a stop that already records the current resource. -/
theorem wp_async {policy : SpawnPolicy} {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M C : FAssn} {Q : Future α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hr : (M ⋆ C) r)
    (hal : Future.align α % 8 = 0)
    (hslot : ∀ slot, slotOf (mk slot) = some slot) (hcap : ∀ slot r', C r' → Cap (mk slot) r')
    (hQ : ∀ slot A c G₁ m₁ k r₁,
      Inv slotOf Done R (upd G₁ 0 (.main r₁ ((c, mk slot, A) :: tk))) m₁ → m₁.current = 0 →
      (M ⋆ headCells α slot A c) r₁ → Q ({ task := some slot, result := none }, s) G₁ m₁ k)
    (heager : ∀ G₁ m₁ k, Inv slotOf Done R (upd G₁ 0 (.main r tk)) m₁ → m₁.current = 0 →
      (proto slotOf Cap Done R).WP 0 eager
        (fun v G₂ m₂ d => Q ({ task := none, result := some v }, s) G₂ m₂ d)
        (upd G₁ 0 (.main r tk)) m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((asyncWithPolicyC policy mk eager : CM Tgt σ (Future α)).run s)
      Q (upd G 0 (.main r tk)) m n :=
  wp_async_from (by rw [upd_upd]; exact hi) hr hal hslot hcap hQ heager

/-! ## The task -/

/-- **A step of the task `u`** that keeps the threads: its new part `r'`, of its target and
record, pending or completed (`TaskA … d'`), the invariant at its next stop. The task runs, so it
is not joined (`hj`). -/
theorem Inv.taskStep {G : ThreadId → Gh Tgt} {m m' : Mem} {u : ThreadId} {r r' : Res}
    {tgt : Tgt} {A : Nat} {d d' : Bool}
    (hi : Inv slotOf Done R (upd G u (.task r tgt A d)) m)
    (ho : FOwned (upd (ownOf (upd G u (.task r tgt A d)) m) u r') rnil m')
    (ht : m'.threads = m.threads) (hT : TaskA slotOf Done R tgt A d' r')
    (hj : joinedB m u = false) :
    Inv slotOf Done R (upd G u (.task r' tgt A d')) m' := by
  have hu : 0 < u := (hi.tasks u r tgt A d (upd_self _ _ _)).1
  have hu0 : (0 : ThreadId) ≠ u := Ne.symm (Nat.ne_of_gt hu)
  have hjb : joinedB m' = joinedB m := by funext w; unfold joinedB; rw [ht]
  have e : ownOf (upd G u (.task r' tgt A d')) m' =
      upd (ownOf (upd G u (.task r tgt A d)) m) u r' := by
    rw [← upd_upd G u (.task r tgt A d) (.task r' tgt A d')]
    exact ownOf_upd ht hj
  refine ⟨by rw [e]; exact ho, ht ▸ hi.t0,
    fun w r₁ tgt' A' d₁ hw => ?_, ?_, fun w hw => ?_, fun w r₁ tgt' A' hw => ?_⟩
  · by_cases hwu : w = u
    · subst hwu; rw [upd_self] at hw; cases hw; exact ⟨hu, hT⟩
    · rw [upd_ne _ _ hwu] at hw
      exact hi.tasks w r₁ tgt' A' d₁ (by rw [upd_ne _ _ hwu]; exact hw)
  · obtain ⟨r₀, tk, w₀, h0, hl, hjd, hn⟩ := hi.main
    rw [upd_ne _ _ hu0] at h0
    refine ⟨r₀, tk, w₀, by rw [upd_ne _ _ hu0]; exact h0, fun c tgt' A' hc => ?_,
      fun w hw hws hnt => ?_, hn⟩
    · obtain ⟨hc0, hr, r₂, d₂, hg⟩ := hl c tgt' A' hc
      refine ⟨hc0, by rw [ht]; exact hr, ?_⟩
      by_cases hcu : c = u
      · subst hcu; rw [upd_self] at hg ⊢; cases hg; exact ⟨r', d', rfl⟩
      · rw [upd_ne _ _ hcu] at hg ⊢; exact ⟨r₂, d₂, hg⟩
    · rw [hjb]; exact hjd w hw (ht ▸ hws) hnt
  · have := hi.outside w (ht ▸ hw)
    by_cases hwu : w = u
    · subst hwu; rw [upd_self] at this; cases this
    · rw [upd_ne _ _ hwu] at this ⊢; exact this
  · rw [hjb]
    by_cases hwu : w = u
    · subst hwu; exact hj
    · rw [upd_ne _ _ hwu] at hw
      exact hi.pend w r₁ tgt' A' (by rw [upd_ne _ _ hwu]; exact hw)

/-- `Enc.align α` is positive when the record's alignment is a multiple of it. -/
theorem enc_align_pos (hal : Future.align α % Enc.align α = 0) : 0 < Enc.align α := by
  rcases Nat.eq_zero_or_pos (Enc.align α) with h | h
  · rw [h, Nat.mod_zero] at hal
    exact absurd hal (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 8 _)))
  · exact h

/-- The result's address in an aligned record is aligned for `α`. -/
theorem result_aligned {A : Nat} (hA : A % Future.align α = 0)
    (hal : Future.align α % Enc.align α = 0) : (A + Future.resultOff α) % Enc.align α = 0 := by
  have h1 : A % Enc.align α = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_of_mod_eq_zero hA))
  have h2 : Future.resultOff α % Enc.align α = 0 := alignUp_mod' (enc_align_pos hal)
  rw [Nat.add_mod, h1, h2]; simp

/-- **`Future.complete`** (the task's last step): the store of the result `v` into the record's
result cells; for a zero-size `α` the store writes no byte and is checked with the record's
extent and address (`FTotalTriple.store_zeroSize`). -/
theorem complete_tt {slot : Ptr} {A : Nat} {b : BlockId} {v : α}
    (hpb : slot.block = some b) (h0 : slot.off = 0) (hA : A % Future.align α = 0)
    (hal : Future.align α % Enc.align α = 0) (hv : (Enc.encode v).size = Enc.size α) :
    FTTriple (resCells α slot A (resPending α) ⋆ (bext b (Future.size α) .heap ⋆ known b A))
      (Future.complete slot v)
      (fun _ => resCells α slot A (resDone v) ⋆ (bext b (Future.size α) .heap ⋆ known b A)) := by
  have hle := Future.resultOff_add_le_size (α := α)
  have hal' := result_aligned hA hal
  have hoff : (slot.add (Future.resultOff α : Int)).off.toNat = Future.resultOff α := by
    simp [Ptr.add, h0]
  have hqb : (slot.add (Future.resultOff α : Int)).block = some b := by simpa [Ptr.add] using hpb
  have hsz : (resPending α).size = Future.size α - Future.resultOff α := by simp [resPending, resLen]
  unfold Future.complete
  by_cases hz : Enc.size α = 0
  · have hw : (Enc.encode v).size = 0 := hv.trans hz
    have he : resDone v = resPending α := by
      simp only [resDone, Array.eq_empty_of_size_eq_zero hw]
      exact writeBytes_empty (Nat.zero_le _)
    rw [he]
    refine FTTriple.frameL (FTTriple.ofSeq (FTotalTriple.store_zeroSize (f := Frac.one)
      (S := Future.size α) (K := .heap) (A := A) (al := Enc.align α) v hw hqb
      (by simp [Ptr.add, h0]) (by rw [hoff]; exact Nat.le_trans (Nat.le_add_right _ _) hle)
      (by rw [hoff]; exact hal') (by rw [hoff]; simp [BlockKind.mappedLo]) (by decide)).1
      (ThreadLocal.store fun _ _ _ _ x h1 h2 => absurd h2 (by rw [hw]; omega)))
  · have hst := FTotalTriple.store_bytesAt (q := slot.add (Future.resultOff α : Int)) (k := 0)
      (al := Enc.align α) (A := A) (S := Future.size α) (K := .heap) (bs := resPending α) v
      (by omega) (by rw [hsz]; omega) (by rw [hoff]; simpa using hal') (by decide)
    rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero] at hst
    exact FTTriple.frame (FTTriple.ofSeq hst.1 (ThreadLocal.store fun b' hb' r hp x h1 h2 =>
      OwnsPtr.bytesAt b' hb' r hp x h1 (by rw [hsz]; omega)))

/-- **The task's run** (strict), for every task body: a body that ends with a result `v`
satisfying `R`, with the invariant at its stop and its part holding the record's undefined
result cells, the record's extent and `Done tgt v`, then `Future.complete`, ends as the protocol
requires (`QKid`: completed, with its result in the record). The
hypotheses `hlaw` (the result's bytes have `α`'s size) and `hal` (the record's alignment is a
multiple of `α`'s, `decide` for a concrete `α`) are per type. -/
theorem task_wp {u : ThreadId} {tgt : Tgt} {slot : Ptr} {A : Nat} {body : ConcM Tgt α}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat}
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α)
    (hal : Future.align α % Enc.align α = 0)
    (hbody : (proto slotOf Cap Done R).WP u body (fun v G' m' _ => R v ∧ m'.current = u ∧
      ∃ r', Inv slotOf Done R (upd G' u (.task r' tgt A false)) m' ∧
        (⟪slotOf tgt = some slot⟫ ⋆ ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆
          Done tgt v)) r') G m n) :
    (proto slotOf Cap Done R).WP u (body >>= fun v => ConcM.liftMem (Future.complete slot v))
      ((proto slotOf Cap Done R).QKid u) G m n := by
  refine WP.bind (WP.mono (fun v G' m' d ⟨hR, hc, r', hi, hp⟩ => ?_) hbody)
  have hu : 0 < u := (hi.tasks u r' tgt A false (upd_self _ _ _)).1
  have hj : joinedB m' u = false := hi.pend u r' tgt A (upd_self _ _ _)
  have htl : u < m'.threads.size := by
    refine Nat.lt_of_not_le fun h => ?_
    have := hi.outside u h
    rw [upd_self] at this; cases this
  have ho := hi.own
  have hown : ownOf (upd G' u (.task r' tgt A false)) m' u = r' := by
    simp [ownOf, hj, Gh.res]
  obtain ⟨hsl, r₁, r₂, hd, e, ⟨r₃, r₄, hd', e', hcells, b, hb⟩, hdone⟩ := sep_lift.mp hp
  obtain ⟨⟨hpb, h0, hA⟩, hbk⟩ := sep_lift.mp hb
  have hpre : ((resCells α slot A (resPending α) ⋆ (bext b (Future.size α) .heap ⋆ known b A)) ⋆
      Done tgt v) r' := ⟨r₁, r₂, hd, e, ⟨r₃, r₄, hd', e', hcells, hbk⟩, hdone⟩
  refine WP.liftMem_fowned ((complete_tt hpb h0 hA hal (hlaw v hR)).frame (R := Done tgt v)) ho hc
    htl (by rw [hown]; exact hpre) fun _ m'' r'' _ _ ho'' hq _ hth _ _ _ _ _ => ?_
  have hT : TaskA slotOf Done R tgt A true r'' := by
    obtain ⟨r₅, r₆, hd₅, e₅, ⟨r₇, r₈, hd₇, e₇, hc₇, hbk₇⟩, hdn⟩ := hq
    exact ⟨slot, v, sep_lift.mpr ⟨⟨hsl, hR⟩, r₅, r₆, hd₅, e₅,
      ⟨r₇, r₈, hd₇, e₇, hc₇, b, sep_lift.mpr ⟨⟨hpb, h0, hA⟩, hbk₇⟩⟩, hdn⟩⟩
  have hi'' := Inv.taskStep hi ho'' hth hT hj
  exact ⟨.task r'' tgt A true, hi'', ⟨r'', tgt, A, rfl⟩⟩

/-! ## `await` and `cancel` -/

theorem sep_lift_right {φ : Prop} {X H : FAssn} {r : Res} (h : (X ⋆ (⟪φ⟫ ⋆ H)) r) :
    φ ∧ (X ⋆ H) r := by
  obtain ⟨r₁, r₂, hd, e, hX, hH⟩ := h
  obtain ⟨hφ, hH⟩ := sep_lift.mp hH
  exact ⟨hφ, r₁, r₂, hd, e, hX, hH⟩

theorem sep_lift_mid {φ : Prop} {M F H : FAssn} {r : Res} (h : ((M ⋆ (⟪φ⟫ ⋆ F)) ⋆ H) r) :
    φ ∧ ((M ⋆ F) ⋆ H) r := by
  obtain ⟨r₁, r₂, hd, e, hMF, hH⟩ := h
  obtain ⟨hφ, hMF⟩ := sep_lift_right hMF
  exact ⟨hφ, r₁, r₂, hd, e, hMF, hH⟩

/-- **The read of the task's id** from the record's first word, which `main` keeps. -/
theorem tid_tt {slot : Ptr} {A : Nat} {c : ThreadId} (hal8 : Future.align α % 8 = 0) :
    FTTriple (headCells α slot A c) (load ThreadId 8 slot)
      (fun x => ⟪x = c⟫ ⋆ headCells α slot A c) := by
  refine FTTriple.lift fun ⟨h0, hA⟩ => ?_
  have h8 : (Enc.encode c).size = 8 := LawfulEnc.size_encode c
  have hs8 : Enc.size ThreadId = 8 := (LawfulEnc.size_encode c).symm.trans h8
  have hro := Future.eight_le_resultOff (α := α)
  have hHs : (headBytes α c).size = Future.resultOff α := by
    rw [headBytes, writeBytes_size _ _ _ (by simp [h8]; omega)]; simp
  have hld := FTotalTriple.load_bytesAt (q := slot) (k := 0) (al := 8) (A := A)
    (S := Future.size α) (K := .heap) (bs := headBytes α c) (v := c) (by omega)
    (by rw [hHs]; omega)
    (by rw [h0]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal8)
      (Nat.dvd_of_mod_eq_zero hA)))
    (by rw [hs8, ← h8, headBytes, extract_writeBytes _ _ _ (by simp [h8]; omega)]
        exact LawfulEnc.decode_encode c)
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero] at hld
  exact (FTTriple.ofSeq hld.1 (ThreadLocal.load fun b hb r hp x h1 h2 =>
    OwnsPtr.bytesAt b hb r hp x h1 (by rw [hHs]; omega))).conseq (fun _ h => h)
    fun _ _ h => sep_mono_right (fun _ h' => sep_lift.mpr ⟨⟨h0, hA⟩, h'⟩) h

/-- **`Future.take`** after the join: the load of the result `v` from the result cells (for a
zero-size `α`, with the record's extent and address), then the `free` of the whole record, whose
bytes are `main`'s first bytes and the task's result cells, with the record's full extent. -/
theorem take_tt {slot : Ptr} {A : Nat} {c : ThreadId} {v : α}
    (hal : Future.align α % Enc.align α = 0) (hv : (Enc.encode v).size = Enc.size α)
    (hd : Enc.decode (Enc.encode v) = (pure v : Result α)) :
    FTTriple (headCells α slot A c ⋆ (resCells α slot A (resDone v) ⋆ recExt α slot A))
      (Future.take α slot) (fun x => ⟪x = v⟫ ⋆ emp) := by
  have hle := Future.resultOff_add_le_size (α := α)
  have hro := Future.eight_le_resultOff (α := α)
  have h8 : (Enc.encode c).size = 8 := LawfulEnc.size_encode c
  have hHs : (headBytes α c).size = Future.resultOff α := by
    rw [headBytes, writeBytes_size _ _ _ (by simp [h8]; omega)]; simp
  have hRs : (resDone v).size = Future.size α - Future.resultOff α := by
    rw [resDone, writeBytes_size _ _ _ (by simp [resPending, resLen, hv]; omega)]
    simp [resPending, resLen]
  refine FTTriple.pre (P := FAssn.ex fun b : BlockId =>
    ⟪slot.block = some b ∧ slot.off = 0 ∧ A % Future.align α = 0⟫ ⋆
      ((up (bytesAt slot A (Future.size α) .heap (headBytes α c)) ⋆
        resCells α slot A (resDone v)) ⋆ (bext b (Future.size α) .heap ⋆ known b A))) ?_
    fun r h => ?_
  · refine FTTriple.ex fun b => FTTriple.lift fun ⟨hpb, h0, hA⟩ => ?_
    have hal' := result_aligned hA hal
    have hoff : (slot.add (Future.resultOff α : Int)).off.toNat = Future.resultOff α := by
      simp [Ptr.add, h0]
    have hqb : (slot.add (Future.resultOff α : Int)).block = some b := by
      simpa [Ptr.add] using hpb
    -- the load of the result
    have hld : FTTriple ((up (bytesAt slot A (Future.size α) .heap (headBytes α c)) ⋆
          resCells α slot A (resDone v)) ⋆ (bext b (Future.size α) .heap ⋆ known b A))
        (load α (Enc.align α) (slot.add (Future.resultOff α : Int)))
        (fun x => ⟪x = v⟫ ⋆ ((up (bytesAt slot A (Future.size α) .heap (headBytes α c)) ⋆
          resCells α slot A (resDone v)) ⋆ (bext b (Future.size α) .heap ⋆ known b A))) := by
      by_cases hz : Enc.size α = 0
      · have he : Enc.encode v = #[] := Array.eq_empty_of_size_eq_zero (hv.trans hz)
        have h := FTTriple.ofSeq (FTotalTriple.load_zeroSize (f := Frac.one)
          (S := Future.size α) (K := .heap) (A := A) (al := Enc.align α) (v := v) hz
          (by rw [← he]; exact hd) hqb (by simp [Ptr.add, h0])
          (by rw [hoff]; omega) (by rw [hoff]; exact hal')
          (by rw [hoff]; simp [BlockKind.mappedLo])).1
          (ThreadLocal.load fun _ _ _ _ x h1 h2 => absurd h2 (by rw [hz]; omega))
        exact (FTTriple.frameL h).conseq (fun _ h => h) fun _ _ h => by
          obtain ⟨r₁, r₂, hd₁, e₁, h₁, h₂⟩ := h
          obtain ⟨hx, h₂⟩ := sep_lift.mp h₂
          exact sep_lift.mpr ⟨hx, r₁, r₂, hd₁, e₁, h₁, h₂⟩
      · have h := FTotalTriple.load_bytesAt (q := slot.add (Future.resultOff α : Int)) (k := 0)
          (al := Enc.align α) (A := A) (S := Future.size α) (K := .heap) (bs := resDone v)
          (v := v) (by omega) (by rw [hRs]; omega) (by rw [hoff]; simpa using hal')
          (by
            show Enc.decode ((writeBytes (resPending α) 0 (Enc.encode v)).extract 0
              (0 + Enc.size α)) = pure v
            rw [← hv, extract_writeBytes _ _ _ (by simp [resPending, resLen, hv]; omega)]
            exact hd)
        rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero] at h
        have h' := FTTriple.ofSeq h.1 (ThreadLocal.load fun b' hb' r hp x h1 h2 =>
          OwnsPtr.bytesAt b' hb' r hp x h1 (by rw [hRs]; omega))
        exact ((FTTriple.frameL
          (R := up (bytesAt slot A (Future.size α) .heap (headBytes α c))) h').frame
          (R := bext b (Future.size α) .heap ⋆ known b A)).conseq (fun _ h => h) fun _ _ h => by
          obtain ⟨r₁, r₂, hd₁, e₁, ⟨r₃, r₄, hd₃, e₃, hH, hx⟩, hE⟩ := h
          obtain ⟨hx, hRC⟩ := sep_lift.mp hx
          exact sep_lift.mpr ⟨hx, r₁, r₂, hd₁, e₁, ⟨r₃, r₄, hd₃, e₃, hH, hRC⟩, hE⟩
    unfold Future.take
    refine hld.bind fun x => FTTriple.lift fun hx => ?_
    subst x
    -- the record's bytes, whole, with its extent
    have hall : ∀ r, ((up (bytesAt slot A (Future.size α) .heap (headBytes α c)) ⋆
        resCells α slot A (resDone v)) ⋆ (bext b (Future.size α) .heap ⋆ known b A)) r →
        (known b A ⋆ (up (bytesAt slot A (Future.size α) .heap (headBytes α c ++ resDone v)) ⋆
          bext b (Future.size α) .heap)) r := by
      intro r h
      obtain ⟨r₁, r₂, hd₁, e₁, h₁, h₂⟩ := h
      have h₁' := sep_up h₁
      have hcat : up (bytesAt slot A (Future.size α) .heap (headBytes α c ++ resDone v)) r₁ :=
        ⟨bytesAt_append (by rw [hHs]; exact h₁'.1), h₁'.2⟩
      exact sep_comm (sep_assoc' ⟨r₁, r₂, hd₁, e₁, hcat, h₂⟩)
    have hf := FTTotalTriple.ofSeq (FTotalTriple.free (p := slot) (A := A) (K := .heap) (S := Future.size α)
      (bs := headBytes α c ++ resDone v) hpb (by simp only [Array.size_append, hHs, hRs]; omega)
      h0 size_pos (by decide))
      (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hpb
        (by simp only [Array.size_append, hHs, hRs]; omega) h0)
    refine FTTriple.pre (FTTriple.eupd_post ((hf.toPartial.frameL (R := known b A)).bind
      fun _ => FTTriple.ret' (Q := fun x => known b A ⋆ (⟪x = v⟫ ⋆ emp)) v
        fun _ h => sep_mono_right (fun _ h => sep_lift.mpr ⟨rfl, h⟩) h)
      fun _ => Auto.known_drop) hall
  · obtain ⟨r₁, r₂, hd₁, e₁, hH, r₃, r₄, hd₃, e₃, hRC, b, hb⟩ := h
    obtain ⟨-, hH⟩ := sep_lift.mp hH
    obtain ⟨hψ, hE⟩ := sep_lift.mp hb
    exact ⟨b, sep_lift.mpr ⟨hψ, sep_assoc' ⟨r₁, r₂, hd₁, e₁, hH, r₃, r₄, hd₃, e₃, hRC, hE⟩⟩⟩

/-- `main`'s part and a completed task's part, put together at the join, rearranged for the take
(`take_tt`): `main`'s own resource `M`, the task's end state `D` and the future's storage `F`,
then the record's pieces. -/
theorem join_rearrange {M F H X D : FAssn} {r : Res} (h : (((M ⋆ F) ⋆ H) ⋆ (X ⋆ D)) r) :
    (((M ⋆ D) ⋆ F) ⋆ (H ⋆ X)) r := by
  have h1 := sep_mono_right (fun _ h => sep_comm (sep_assoc' h)) (sep_assoc h)
  exact sep_mono_left (fun _ h => sep_assoc' (sep_mono_right (fun _ h => sep_comm h)
    (sep_assoc h))) (sep_assoc' h1)

/-- **The consumption of a pending future** by `main` (`consumeC`: the join of its task, the
take of the result, which frees the record, and the store of the consumed future into the
future's storage `F`, by the client's `hstore`), for every client: `main` gets the result `v`,
which satisfies `R`, and the task's end state `Done tgt v`, and the entry leaves the table.
`hsh`: `main`'s part holds no partial read share (`FOwned.join`). -/
private theorem wp_consume_step {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((consumeC p slot c : CM Tgt σ α).run s) Q
      G m n := by
  unfold consumeC
  simp only [StateT.run_bind]
  obtain ⟨hr₀, hne, hiw⟩ := hi.claim hc hm
  refine WP.bind (WP.joinC hr₀ (handleOpen_own hr₀ hc.symm rfl) (by rw [hc]; exact hne)
    fun k _ => ⟨.main r tk (some c), hiw, fun G₁ m₃ hg hi₃ => ?_⟩)
  obtain ⟨r₀, tk₀, _, h0, hl, -, -⟩ := hi₃.main
  rw [hg] at h0; cases h0
  obtain ⟨hc0, hrec, rc, d, hgc⟩ := hl c tgt A hm
  rw [ite_eq_left rfl] at hrec
  refine ⟨fun _ => ⟨hc0, (Array.getElem?_eq_some_iff.mp hrec).1, trivial,
    joinValid_of hrec rfl rfl rfl (joinCycle_of_free fun r h => ?_)⟩, fun hf m₄ hj => ?_⟩
  · rw [hi₃.t0] at h; cases h; exact .inl rfl
  obtain ⟨rc', tgt', A', hfc⟩ := hf
  rw [hgc] at hfc; cases hfc
  -- the parts before the join are disjoint
  have ho₃ := hi₃.own
  have hsz₃ : 0 < m₃.threads.size := (Array.getElem?_eq_some_iff.mp hi₃.t0).1
  have hcs : c < m₃.threads.size := (Array.getElem?_eq_some_iff.mp hrec).1
  have e0 : ownOf G₁ m₃ 0 = r := by simp [ownOf, joinedB_zero, hg, Gh.res]
  have ec : ownOf G₁ m₃ c = rc := by simp [ownOf, joinedB, hrec, hgc, Gh.res]
  have hdj : FHeap.Disjoint r.heap rc.heap := by
    have := ho₃.disj (u := 0) (v := c) hsz₃ hcs (Ne.symm (Nat.ne_of_gt hc0))
    rwa [e0, ec] at this
  obtain ⟨hi₄, hT⟩ := Inv.join hi₃ hg hgc hm (hsh r hr) hj
  obtain ⟨slot', v, hT⟩ := hT
  obtain ⟨⟨hsl', hR⟩, hT⟩ := sep_lift.mp hT
  rw [hsl] at hsl'; cases hsl'
  have hj₄ : m₄.current = 0 := (join_threads hrec hj).1
  obtain ⟨hvs, hvd⟩ := hlaw v hR
  have hrc := join_rearrange (show (((M ⋆ F) ⋆ headCells α slot A c) ⋆
    ((resCells α slot A (resDone v) ⋆ recExt α slot A) ⋆ Done tgt v)) (rsum r rc) from
    ⟨r, rc, hdj, rfl, hr, hT⟩)
  -- the take
  have ho₄ := hi₄.own
  have hsz₄ : 0 < m₄.threads.size := (Array.getElem?_eq_some_iff.mp hi₄.t0).1
  dsimp only
  refine WP.bind (WP.callMC_fowned ((take_tt hal hvs hvd).frameL
    (R := (M ⋆ Done tgt v) ⋆ F)) ho₄ hj₄ (hj₄ ▸ hsz₄)
    (by rw [ownOf_main]; exact hrc)
    fun x m₅ r₅ _ ho₅ hq₅ hc₅ ht₅ => ?_)
  obtain ⟨rfl, hpost₅⟩ := sep_lift_right hq₅
  have hi₅ := Inv.mainStep hi₄ ho₅ ht₅
  have ho₅' := hi₅.own
  have hsz₅ : 0 < m₅.threads.size := (Array.getElem?_eq_some_iff.mp hi₅.t0).1
  -- the store of the consumed future
  dsimp only
  refine WP.bind (WP.callMC_fowned ((hstore x).frameL (R := M ⋆ Done tgt x)) ho₅' hc₅
    (hc₅ ▸ hsz₅) (by rw [ownOf_main]; exact sep_emp.mp hpost₅)
    fun _ m₆ r₆ _ ho₆ hq₆ hc₆ ht₆ => WP.callC (WP.errnoReturn ?_))
  -- libc's change of `errno`
  have hi₇ := ErrnoStable.changeErrno (P := proto slotOf Cap Done R) (Inv.mainStep hi₅ ho₆ ht₆)
    (by rw [hc₆, ht₆]; exact hsz₅)
  exact hQ x G₁ _ k r₆ hR hi₇ (m₆.changeErrno_current.trans hc₆) hq₆

/-- Consume at a stop where the ghost map already records the current main resource. -/
theorem wp_consume {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((consumeC p slot c : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_consume_step (by rw [upd_upd]; exact hi) hc hr hsh hm hsl hal hlaw hstore hQ

/-- Only the task field selects the pending branch of await and cancel. A zero-byte result
can already decode to a value even while the task is pending. -/
theorem load_task_of_eq {p slot : Ptr} {F : FAssn} {result : Option α}
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := some slot, result }⟫ ⋆ F)) :
    FTTriple F (load (Future α) (Future.align α) p) (fun f => ⟪f.task = some slot⟫ ⋆ F) :=
  hload.post fun _ _ h => by
    obtain ⟨rfl, hF⟩ := sep_lift.mp h
    exact sep_lift.mpr ⟨rfl, hF⟩

/-- **`await` of a pending future** by `main`, for every client: the read of the future from its
storage `F` (the client's `hload`), the read of the task's id from the record's first word
(`tid_tt`), then the consumption (`wp_consume`). -/
theorem wp_await_task_from {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f.task = some slot⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q
      G m n := by
  have ho := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  unfold awaitC
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned ((hload.frameL (R := M)).frame (R := headCells α slot A c))
    ho hc (hc ▸ hsz) (by rw [ownOf_main]; exact hr)
    fun f m₁ r₁ _ ho₁ hq₁ hc₁ ht₁ => ?_)
  obtain ⟨htask, hq₁⟩ := sep_lift_mid hq₁
  have hi₁ := Inv.mainStep hi ho₁ ht₁
  have ho₁' := hi₁.own
  simp only [htask, StateT.run_bind]
  refine WP.bind (WP.callMC_fowned ((tid_tt hal8).frameL (R := M ⋆ F)) ho₁' hc₁
    (by rw [ht₁]; exact hsz) (by rw [ownOf_main]; exact hq₁)
    fun t m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
  obtain ⟨rfl, hpost₂⟩ := sep_lift_right hq₂
  dsimp only
  exact wp_consume_step (Inv.mainStep hi₁ ho₂ ht₂)
    hc₂ hpost₂ hsh hm hsl hal hlaw hstore hQ

/-- Specialization of `wp_await_task_from` at a stop that already records the current resource. -/
theorem wp_await_task {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f.task = some slot⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_await_task_from (by rw [upd_upd]; exact hi) hc hr hsh hm hsl hal8 hal hlaw hload hstore hQ

/-- `requestCancel` and `dropCancel` change only the cancelation requests. -/
theorem cancels_step {f : Mem → Mem} {G : ThreadId → Gh Tgt} {m m' : Mem} {x : PUnit}
    (hf : ∀ m : Mem, ∃ so cs, f m = { m with scOff := so, cancels := cs })
    (h : ((modify f : MemM PUnit).run m).run = some (.ok (x, m')))
    (hi : Inv slotOf Done R G m) : Inv slotOf Done R G m' ∧ m'.current = m.current ∧
      m'.threads = m.threads := by
  rw [Proto.modify_ok h]
  obtain ⟨so, cs, e⟩ := hf m
  rw [e]; exact ⟨hi.cancels so cs, rfl, rfl⟩

/-- **`cancel` of a pending future** by `main`, for every client: as `await` (`wp_await`), with a
stop and the cancelation request before the consumption, which the task may or may not
acknowledge (its body's proof covers both, `wp_checkCancel`), and the request's drop after. -/
theorem wp_cancel_task_from {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f.task = some slot⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q
      G m n := by
  have ho := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  unfold cancelC
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned ((hload.frameL (R := M)).frame (R := headCells α slot A c))
    ho hc (hc ▸ hsz) (by rw [ownOf_main]; exact hr)
    fun f m₁ r₁ _ ho₁ hq₁ hc₁ ht₁ => ?_)
  obtain ⟨htask, hq₁⟩ := sep_lift_mid hq₁
  have hi₁ := Inv.mainStep hi ho₁ ht₁
  have ho₁' := hi₁.own
  simp only [htask, StateT.run_bind]
  refine WP.bind (WP.callMC_fowned ((tid_tt hal8).frameL (R := M ⋆ F)) ho₁' hc₁
    (by rw [ht₁]; exact hsz) (by rw [ownOf_main]; exact hq₁)
    fun t m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
  obtain ⟨htid, hpost₂⟩ := sep_lift_right hq₂
  subst t
  have hi₂ := Inv.mainStep hi₁ ho₂ ht₂
  dsimp only
  simp only [StateT.run_lift]
  -- the stop before the request
  refine WP.bind (WP.bind (WP.map (WP.sync fun k _ => ⟨.main r₂ tk, hi₂,
    fun G₁ m₃ hg hi₃ _ => WP.pure' ?_⟩)))
  have hi₃' : Inv slotOf Done R (upd G₁ 0 (.main r₂ tk)) { m₃ with current := 0 } :=
    (Inv.resume hg hi₃).current 0
  dsimp only
  refine WP.bind (WP.callMC (fun e he => by
    unfold Future.requestCancel at he
    exact (Proto.MemM.modify_err he).elim) fun _ m₄ hrc => ?_)
  unfold Future.requestCancel at hrc
  obtain ⟨hi₄, hc₄, ht₄⟩ := cancels_step (fun m => by
    by_cases h : m.cancels.contains c
    · exact ⟨m.scOffIf true, m.cancels, ite_eq_left h⟩
    · exact ⟨_, _, ite_eq_right h⟩) hrc hi₃'
  refine ⟨by rw [ht₄], ?_⟩
  dsimp only
  refine WP.bind (wp_consume_step hi₄ hc₄ hpost₂ hsh hm hsl hal hlaw hstore
    fun v G₅ m₅ k₅ r₅ hR hi₅ hc₅ hq₅ => ?_)
  dsimp only
  refine WP.bind (WP.callMC (fun e he => by
    unfold Future.dropCancel at he
    exact (Proto.MemM.modify_err he).elim) fun _ m₆ hdc => ?_)
  unfold Future.dropCancel at hdc
  obtain ⟨hi₆, hc₆, ht₆⟩ := cancels_step (G := upd G₅ 0 (.main r₅ (tk.filter (·.1 != c))))
    (fun m => ⟨m.scOff, _, rfl⟩) hdc hi₅
  refine ⟨by rw [ht₆], WP.pure' ?_⟩
  exact hQ v G₅ m₆ k₅ r₅ hR hi₆ (hc₆.trans hc₅) hq₅

/-- Specialization of `wp_cancel_task_from` at a stop that already records the current resource. -/
theorem wp_cancel_task {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f.task = some slot⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_cancel_task_from (by rw [upd_upd]; exact hi) hc hr hsh hm hsl hal8 hal hlaw hload hstore hQ

/-- **`await` of a consumed future** (strict; `Io.async` ran the task in `main`): the read of
the future from its storage `F` (the client's `hload`), then its stored result, with no stop. -/
theorem wp_await_consumed_from {io : Io} {p : Ptr} {v : α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M F : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0) (hr : (M ⋆ F) r)
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := none, result := some v }⟫ ⋆ F))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (M ⋆ F) r₁ → Q (v, s) G m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q
      G m n := by
  have ho := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  unfold awaitC
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned (hload.frameL (R := M)) ho hc (hc ▸ hsz)
    (by rw [ownOf_main]; exact hr)
    fun f m₁ r₁ _ ho₁ hq₁ hc₁ ht₁ => ?_)
  obtain ⟨rfl, hpost₁⟩ := sep_lift_right hq₁
  dsimp only
  exact FutureProto.settled_wp (hQ m₁ r₁ (Inv.mainStep hi ho₁ ht₁) hc₁ hpost₁)

/-- Specialization of `wp_await_consumed_from` at a stop that already records the current resource. -/
theorem wp_await_consumed {io : Io} {p : Ptr} {v : α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M F : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0) (hr : (M ⋆ F) r)
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := none, result := some v }⟫ ⋆ F))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (M ⋆ F) r₁ → Q (v, s) (upd G 0 (.main r tk)) m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_await_consumed_from (by rw [upd_upd]; exact hi) hc hr hload
    fun m₁ r₁ hi₁ => hQ m₁ r₁ (by rw [upd_upd] at hi₁; exact hi₁)

/-! ## The future's storage

The client obligations `hload`/`hstore` of `wp_await`/`wp_cancel` for a future stored in owned
bytes of its own (a stack, heap or global block). -/

/-- A future's bytes have the future's size: pending, or consumed with a result of `α`'s size. -/
theorem pending_size (slot : Ptr) :
    (Enc.encode ({ task := some slot, result := none } : Future α)).size = Future.size α :=
  (Future.task_bytes (α := α) (some slot)).1

/-- Read the decoded value while retaining ownership of the original bytes. -/
theorem loadFutureDecoded_tt {p : Ptr} {A S : Nat} {K : BlockKind} {f decoded : Future α}
    (ha : (A + p.off.toNat) % Future.align α = 0) (hsz : (Enc.encode f).size = Future.size α)
    (hd : Enc.decode (Enc.encode f) = (pure decoded : Result (Future α))) :
    FTTriple (up (bytesAt p A S K (Enc.encode f))) (load (Future α) (Future.align α) p)
      (fun g => ⟪g = decoded⟫ ⋆ up (bytesAt p A S K (Enc.encode f))) := by
  have hs : Enc.size (Future α) = Future.size α := rfl
  have hld := FTotalTriple.load_bytesAt (q := p) (k := 0) (al := Future.align α) (A := A) (S := S)
    (K := K) (bs := Enc.encode f) (v := decoded) (by rw [hs]; exact size_pos) (by rw [hs, hsz]; omega)
    (by simpa using ha)
    (by rw [Nat.zero_add, hs, ← hsz, Array.extract_size]; exact hd)
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero] at hld
  exact FTTriple.ofSeq hld.1 (ThreadLocal.load fun b hb r hp x h1 h2 =>
    OwnsPtr.bytesAt b hb r hp x h1 (by rw [hsz, ← hs]; omega))

/-- **The read of a stored future** `f` that reads back as itself (`Future.decode_pending`,
`Future.decode_consumed`), at an address aligned for the future. -/
theorem loadFuture_tt {p : Ptr} {A S : Nat} {K : BlockKind} {f : Future α}
    (ha : (A + p.off.toNat) % Future.align α = 0) (hsz : (Enc.encode f).size = Future.size α)
    (hd : Enc.decode (Enc.encode f) = (pure f : Result (Future α))) :
    FTTriple (up (bytesAt p A S K (Enc.encode f))) (load (Future α) (Future.align α) p)
      (fun g => ⟪g = f⟫ ⋆ up (bytesAt p A S K (Enc.encode f))) :=
  loadFutureDecoded_tt ha hsz hd

/-- The pending task survives decoding for every result size. At size zero the client
must show that the empty result decodes successfully. -/
theorem loadPending_tt {p slot : Ptr} {A S : Nat} {K : BlockKind}
    (ha : (A + p.off.toNat) % Future.align α = 0)
    (hzero : Enc.size α = 0 → ∃ v : α, Enc.decode #[] = (pure v : Result α)) :
    FTTriple (up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future α))))
      (load (Future α) (Future.align α) p)
      (fun g => ⟪g.task = some slot⟫ ⋆
        up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future α)))) := by
  by_cases hz : Enc.size α = 0
  · obtain ⟨v, hd⟩ := hzero hz
    exact load_task_of_eq (loadFutureDecoded_tt ha (pending_size slot)
      (Future.decode_pending_zero slot hz hd))
  · exact load_task_of_eq (loadFuture_tt ha (pending_size slot) (Future.decode_pending slot hz))

/-- Write a future into its storage, including fresh undefined bytes. -/
theorem storeFutureBytes_tt {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {f' : Future α}
    (ha : (A + p.off.toNat) % Future.align α = 0) (hsz : bs.size = Future.size α)
    (hsz' : (Enc.encode f').size = Future.size α) (hK : K ≠ .constGlobal) :
    FTTriple (up (bytesAt p A S K bs)) (store (Future.align α) p f')
      (fun _ => up (bytesAt p A S K (Enc.encode f'))) := by
  have hst := FTotalTriple.store_bytesAt (q := p) (k := 0) (al := Future.align α) (A := A)
    (S := S) (K := K) (bs := bs) f' (by rw [hsz']; exact size_pos)
    (by rw [hsz, hsz']; omega) (by simpa using ha) hK
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.add_zero,
    writeBytes_all (by rw [hsz, hsz'])] at hst
  exact FTTriple.ofSeq hst.1 (ThreadLocal.store fun b hb r hp x h1 h2 =>
    OwnsPtr.bytesAt b hb r hp x h1 (by rw [hsz, ← hsz']; omega))

/-- **The store of a future** `f'` over a stored future `f`, at an address aligned for the
future, not into a `const` global. -/
theorem storeFuture_tt {p : Ptr} {A S : Nat} {K : BlockKind} {f f' : Future α}
    (ha : (A + p.off.toNat) % Future.align α = 0) (hsz : (Enc.encode f).size = Future.size α)
    (hsz' : (Enc.encode f').size = Future.size α) (hK : K ≠ .constGlobal) :
    FTTriple (up (bytesAt p A S K (Enc.encode f))) (store (Future.align α) p f')
      (fun _ => up (bytesAt p A S K (Enc.encode f'))) :=
  storeFutureBytes_tt ha hsz hsz' hK

/-- **`cancel` of a consumed future**: as `await` (`wp_await_consumed`). -/
theorem wp_cancel_consumed_from {io : Io} {p : Ptr} {v : α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M F : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0) (hr : (M ⋆ F) r)
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := none, result := some v }⟫ ⋆ F))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (M ⋆ F) r₁ → Q (v, s) G m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q
      G m n := by
  have ho := hi.own
  have hsz : 0 < m.threads.size := (Array.getElem?_eq_some_iff.mp hi.t0).1
  unfold cancelC
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_fowned (hload.frameL (R := M)) ho hc (hc ▸ hsz)
    (by rw [ownOf_main]; exact hr)
    fun f m₁ r₁ _ ho₁ hq₁ hc₁ ht₁ => ?_)
  obtain ⟨rfl, hpost₁⟩ := sep_lift_right hq₁
  dsimp only
  exact FutureProto.settled_wp (hQ m₁ r₁ (Inv.mainStep hi ho₁ ht₁) hc₁ hpost₁)

/-- Specialization of `wp_cancel_consumed_from` at a stop that already records the current resource. -/
theorem wp_cancel_consumed {io : Io} {p : Ptr} {v : α} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M F : FAssn}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0) (hr : (M ⋆ F) r)
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := none, result := some v }⟫ ⋆ F))
    (hQ : ∀ m₁ r₁, Inv slotOf Done R (upd G 0 (.main r₁ tk)) m₁ → m₁.current = 0 →
      (M ⋆ F) r₁ → Q (v, s) (upd G 0 (.main r tk)) m₁ n) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_cancel_consumed_from (by rw [upd_upd]; exact hi) hc hr hload
    fun m₁ r₁ hi₁ => hQ m₁ r₁ (by rw [upd_upd] at hi₁; exact hi₁)

/-- Specialization of `wp_await_task` when the entire pending future round-trips. -/
theorem wp_await {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := some slot, result := none }⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_await_task hi hc hr hsh hm hsl hal8 hal hlaw (load_task_of_eq hload) hstore hQ

/-- Specialization of `wp_cancel_task` when the entire pending future round-trips. -/
theorem wp_cancel {io : Io} {p slot : Ptr} {c : ThreadId} {tgt : Tgt} {A : Nat} {s : σ}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    {M F : FAssn} {F' : α → FAssn} {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hr : ((M ⋆ F) ⋆ headCells α slot A c) r)
    (hsh : ∀ r', ((M ⋆ F) ⋆ headCells α slot A c) r' → ∀ l, r'.shared l = none)
    (hm : (c, tgt, A) ∈ tk) (hsl : slotOf tgt = some slot)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hlaw : ∀ v, R v → (Enc.encode v).size = Enc.size α ∧
      Enc.decode (Enc.encode v) = (pure v : Result α))
    (hload : FTTriple F (load (Future α) (Future.align α) p)
      (fun f => ⟪f = { task := some slot, result := none }⟫ ⋆ F))
    (hstore : ∀ v, FTTriple F (store (Future.align α) p
      ({ task := none, result := some v } : Future α)) (fun _ => F' v))
    (hQ : ∀ v G₁ m₁ k r₁, R v →
      Inv slotOf Done R (upd G₁ 0 (.main r₁ (tk.filter (·.1 != c)))) m₁ → m₁.current = 0 →
      ((M ⋆ Done tgt v) ⋆ F' v) r₁ → Q (v, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q
      (upd G 0 (.main r tk)) m n :=
  wp_cancel_task hi hc hr hsh hm hsl hal8 hal hlaw (load_task_of_eq hload) hstore hQ

/-- Free the last local block after all futures were joined, in a frame `F` that owns no byte
(ghost state, as an environment fragment `envOwn`). Its bytes may include a settled future of any
result type. The proof uses the extent and the whole byte range. The end holds `F`. -/
theorem wp_free_last_frame {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {F : FAssn}
    {p : Ptr} {A S : Nat} {bs : Array Byte} {b : BlockId} {β : Type} {v : β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) (hc : m.current = 0)
    (hr : (F ⋆ bext b S .stack ⋆ up (bytesAt p A S .stack bs)) r)
    (hF : ∀ r, F r → r.owned = Heap.empty)
    (hb : p.block = some b) (h0 : p.off = 0) (hs : bs.size = S) (hp : 0 < S)
    (hQ : ∀ m' r', Inv slotOf Done R (upd G 0 (.main r' [])) m' → F r' →
      allConsumed m' → Freed m' → Q v G m' n) :
    (proto slotOf Cap Done R).WP 0 ((free p : ConcM Tgt Unit) >>= fun _ => pure v) Q G m n := by
  have ho := hi.own
  have hf := FTTriple.ofSeq (FTotalTriple.free (A := A) (K := .stack) hb hs h0 hp (by decide)).1
    (ThreadLocal.free_of (Within.refl _).sepL (Within.refl _).sepR hb hs h0)
  refine WP.bind (WP.liftMem_fowned (hf.frameL (R := F)) ho hc
    (Array.getElem?_eq_some_iff.mp hi.t0).1
    (by rw [ownOf_main]; exact sep_mono_right (fun _ h => sep_comm h) hr)
    fun _ m' r' _ _ ho' he _ ht _ _ _ _ _ => WP.pure' ?_)
  have hi' := Inv.mainStep hi ho' ht
  have he' := sep_emp.mp he
  exact hQ m' r' hi' he' hi'.allConsumed_main (hi'.freed_of (hF r' he'))

/-- `wp_free_last_frame` when the block is all that `main` owns. -/
theorem wp_free_last {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    {p : Ptr} {A S : Nat} {bs : Array Byte} {b : BlockId} {β : Type} {v : β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m) (hc : m.current = 0)
    (hr : (bext b S .stack ⋆ up (bytesAt p A S .stack bs)) r)
    (hb : p.block = some b) (h0 : p.off = 0) (hs : bs.size = S) (hp : 0 < S)
    (hQ : ∀ m', allConsumed m' → Freed m' → Q v G m' n) :
    (proto slotOf Cap Done R).WP 0 ((free p : ConcM Tgt Unit) >>= fun _ => pure v) Q G m n :=
  wp_free_last_frame (F := FAssn.emp) hi hc (sep_comm (sep_emp.mpr hr))
    (fun _ he => Res.owned_eq_empty he.1 (by rw [he.2.2]; rfl)) hb h0 hs hp
    fun m' _ _ _ hj hf => hQ m' hj hf

/-- A by-value task whose body is a pure Zig result preserves its record until completion. -/
theorem task_wp_value_of {body : Result α} {v : α} {slot : Ptr} {tgt : Tgt} {A : Nat}
    {u : ThreadId} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    (hi : Inv slotOf (fun _ _ => emp) R (upd G u (.task r tgt A false)) m)
    (hp : ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ emp) r)
    (hslot : slotOf tgt = some slot)
    (hbody : body.run = some (.ok v)) (hv : R v)
    (hs : ∀ w, R w → (Enc.encode w).size = Enc.size α)
    (hal : Future.align α % Enc.align α = 0) :
    (proto slotOf Cap (fun _ _ => emp) R).WP u
      (ConcM.liftMem (StateT.lift body) >>= fun w => ConcM.liftMem (Future.complete slot w))
      ((proto slotOf Cap (fun _ _ => emp) R).QKid u) G { m with current := u } n := by
  refine task_wp (tgt := tgt) (A := A) hs hal ?_
  refine WP.liftMem' (fun _ he => by
    have := MemM.lift_err he; rw [hbody] at this; cases this) fun w m' hw => ?_
  obtain ⟨hrun, rfl⟩ := MemM.lift_ok hw
  rw [hbody] at hrun
  cases hrun
  exact ⟨rfl, hv, rfl, r, hi.current u, sep_lift.mpr ⟨hslot, hp⟩⟩

/-- A by-value task with a known exact result. -/
theorem task_wp_value {body : Result α} {v : α} {slot : Ptr} {tgt : Tgt} {A : Nat}
    {u : ThreadId} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    (hi : Inv slotOf (fun _ _ => emp) (fun w => w = v) (upd G u (.task r tgt A false)) m)
    (hp : ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ emp) r)
    (hslot : slotOf tgt = some slot)
    (hbody : body.run = some (.ok v)) (hs : (Enc.encode v).size = Enc.size α)
    (hal : Future.align α % Enc.align α = 0) :
    (proto slotOf Cap (fun _ _ => emp) (fun w => w = v)).WP u
      (ConcM.liftMem (StateT.lift body) >>= fun w => ConcM.liftMem (Future.complete slot w))
      ((proto slotOf Cap (fun _ _ => emp) (fun w => w = v)).QKid u) G { m with current := u } n :=
  task_wp_value_of hi hp hslot hbody rfl (fun w hw => by rw [hw]; exact hs) hal

/-- **A call of a concurrent function by a thread of the protocol**: the call's `CTriple` on a
portion of the thread's part and the token `cur t`, next to the portion `F` that it keeps. `mk r` is the
thread's ghost value with the part `r`. The call can stop, and other threads run then. The protocol owes that the
thread is live (`hlive`) and that a step on its part which leaves `F` keeps the invariant
(`hstep`). -/
theorem wp_callCur {β : Type} {t : ThreadId} {mk : Res → Gh Tgt} {F Pa : FAssn} {x : ConcM Tgt β}
    {Qa : β → FAssn} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    (hx : CTriple (Pa ⋆ cur t) x (fun v => Qa v ⋆ cur t))
    (hmk : ∀ r, (mk r).res = r)
    (hlive : ∀ {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}, Inv slotOf Done R (upd G t (mk r)) m →
      t < m.threads.size ∧ joinedB m t = false)
    (hstep : ∀ {G : ThreadId → Gh Tgt} {m m' : Mem} {r r' : Res},
      Inv slotOf Done R (upd G t (mk r)) m →
      FOwned (upd (ownOf (upd G t (mk r)) m) t r') rnil m' → m'.threads = m.threads →
      (F ⋆ fun _ => True) r' → Inv slotOf Done R (upd G t (mk r')) m')
    (hi : Inv slotOf Done R (upd G t (mk r)) m) (hc : m.current = t) (hp : (F ⋆ Pa) r) :
    (proto slotOf Cap Done R).WP t x (fun v G' m' _ => m'.current = t ∧
      ∃ r', Inv slotOf Done R (upd G' t (mk r')) m' ∧ (F ⋆ Qa v) r') G m n := by
  obtain ⟨rF, ra, hd, rfl, hF, ha⟩ := hp
  have hown : ∀ {G : ThreadId → Gh Tgt} {m : Mem} {r : Res},
      Inv slotOf Done R (upd G t (mk r)) m → ownOf (upd G t (mk r)) m t = r := fun hi => by
    simp only [ownOf, (hlive hi).2, Bool.false_eq_true, ↓reduceIte, upd_self, hmk]
  refine WP.of_upd (g := mk _) rfl (WP.mono (fun v G' m' _ h g' => ?_)
    (WP.call_steps (S := fun g r => ∃ rb, g = mk rb ∧ ((· = r) ⋆ F) rb) (D := fun _ _ _ _ => True)
      (Q := fun v G' m' _ => m'.current = t ∧
        ∃ r', Inv slotOf Done R (upd G' t (mk r')) m' ∧ (F ⋆ Qa v) r')
      hx rfl ?_ ?_ ?_ hi hc ⟨_, upd_self _ _ _, sep_comm ⟨rF, ra, hd, rfl, hF, rfl⟩⟩ ha))
  · obtain ⟨hc', r', hi', hq⟩ := h
    exact ⟨hc', r', by rwa [upd_upd], hq⟩
  · rintro G m r hi ⟨rb, hg, r₁, r₂, hd, rfl, rfl, -⟩
    replace hi : Inv slotOf Done R G m := hi
    rw [← upd_same G t, hg] at hi
    have ho := (hi.current t).own
    have htl := (hlive hi).1
    obtain ⟨rR, hR, -, hh⟩ := ho.part htl
    have hnc := ho.part_noCur hR
    have how := ho.owns t htl
    rw [hown (hi.current t)] at hh how hnc
    exact ⟨⟨_, (hh.split hd).addCur (by simpa only [Ghost.add_assoc] using hnc)⟩,
      ⟨ho.csize ▸ htl, ho.conc.1, ho.conc.2.1⟩, how.sepL rfl rfl, ho.conc.2.2⟩
  · rintro β y Pb Qb htt G m m' r v hi ⟨rb, hg, hrb⟩ hp hr
    replace hi : Inv slotOf Done R G m := hi
    rw [← upd_same G t, hg] at hi
    have hrb' : (Pb ⋆ F) rb := sep_mono_left (fun _ e => by rw [show _ = r from e]; exact hp) hrb
    have htt' : FTTriple ((Pb ⋆ F) ⋆ cur t) y (fun v => (Qb v ⋆ F) ⋆ cur t) :=
      (htt.frame (R := F)).conseq (fun _ h => ac_cast h (by ac_rfl)) fun _ _ h => ac_cast h (by ac_rfl)
    obtain ⟨hsz, r', ⟨r₁, r₂, hd, e, hq, hF⟩, hc', hi'⟩ := (WP.liftMem_fownedCurS
      (P := proto slotOf Cap Done R) (G := G) (n := 0)
      (Q := fun v _ m' _ => ∃ r', (Qb v ⋆ F) r' ∧ m'.current = t ∧
        Inv slotOf Done R (upd G t (mk r')) m')
      htt' (hi.current t).own rfl (hlive hi).1
      (by rw [hown (hi.current t)]; exact hrb')
      fun v m' r' _ _ ho' hq hs => ⟨r', hq, hs.current,
        hstep (hi.current t) ho' hs.threads (sep_mono_right (fun _ _ => trivial) (sep_comm hq))⟩).liftMem_ok hr
    subst e
    exact ⟨_, r₁, hq, ⟨_, rfl, r₁, r₂, hd, rfl, rfl, hF⟩, hsz, hc', hi', trivial⟩
  · rintro G m m' g' r' v d - - hi' hc' ⟨rb, rfl, hrb⟩ hq
    exact ⟨hc', rb, hi', sep_comm (sep_mono_left (fun _ e => by rw [show _ = r' from e]; exact hq) hrb)⟩

/-- `wp_callCur` of a contract that does not name the running thread. -/
theorem wp_call {β : Type} {t : ThreadId} {mk : Res → Gh Tgt} {F Pa : FAssn} {x : ConcM Tgt β}
    {Qa : β → FAssn} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} (hx : CTriple Pa x Qa)
    (hmk : ∀ r, (mk r).res = r)
    (hlive : ∀ {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}, Inv slotOf Done R (upd G t (mk r)) m →
      t < m.threads.size ∧ joinedB m t = false)
    (hstep : ∀ {G : ThreadId → Gh Tgt} {m m' : Mem} {r r' : Res},
      Inv slotOf Done R (upd G t (mk r)) m →
      FOwned (upd (ownOf (upd G t (mk r)) m) t r') rnil m' → m'.threads = m.threads →
      (F ⋆ fun _ => True) r' → Inv slotOf Done R (upd G t (mk r')) m')
    (hi : Inv slotOf Done R (upd G t (mk r)) m) (hc : m.current = t) (hp : (F ⋆ Pa) r) :
    (proto slotOf Cap Done R).WP t x (fun v G' m' _ => m'.current = t ∧
      ∃ r', Inv slotOf Done R (upd G' t (mk r')) m' ∧ (F ⋆ Qa v) r') G m n :=
  wp_callCur hx.frame hmk hlive hstep hi hc hp

/-- **A call of a concurrent function by `main`** (`wp_call`), which keeps `F`. -/
theorem wp_main_call {β : Type} {F Pa : FAssn} {x : ConcM Tgt β} {Qa : β → FAssn}
    {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res} {tk : List (ThreadId × Tgt × Nat)}
    (hx : CTriple Pa x Qa) (hi : Inv slotOf Done R (upd G 0 (.main r tk)) m) (hc : m.current = 0)
    (hp : (F ⋆ Pa) r) :
    (proto slotOf Cap Done R).WP 0 x (fun v G' m' _ => m'.current = 0 ∧
      ∃ r', Inv slotOf Done R (upd G' 0 (.main r' tk)) m' ∧ (F ⋆ Qa v) r') G m n :=
  wp_call (mk := (.main · tk)) hx (fun _ => rfl)
    (fun hi => ⟨(Array.getElem?_eq_some_iff.mp hi.t0).1, joinedB_zero _⟩)
    (fun hi ho ht _ => Inv.mainStep hi ho ht) hi hc hp

/-- **A task with an owned capture can run any function proved on that capture**: a concurrent one,
whose stops other threads use (`wp_call`). The result bytes and extent stay framed until
completion. -/
theorem task_wp_call {body : ConcM Tgt α} {slot : Ptr} {tgt : Tgt} {A : Nat}
    {u : ThreadId} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    (hi : Inv slotOf Done R (upd G u (.task r tgt A false)) m)
    (hp : ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt) r)
    (hslot : slotOf tgt = some slot)
    (hbody : CTriple (Cap tgt) body (fun v => ⟪R v⟫ ⋆ Done tgt v))
    (hs : ∀ v, R v → (Enc.encode v).size = Enc.size α)
    (hal : Future.align α % Enc.align α = 0) :
    (proto slotOf Cap Done R).WP u (body >>= fun v => ConcM.liftMem (Future.complete slot v))
      ((proto slotOf Cap Done R).QKid u) G { m with current := u } n := by
  refine task_wp (tgt := tgt) (A := A) hs hal
    (WP.mono (fun v G' m' _ ⟨hc, r', hi', hpost⟩ => ?_)
      (wp_call (mk := (.task · tgt A false)) hbody (fun _ => rfl) (fun hi => ?_)
        (fun hi ho ht hF => Inv.taskStep hi ho ht ⟨slot, sep_lift.mpr ⟨hslot, hF⟩⟩
          (hi.pend u _ tgt A (upd_self _ _ _))) (hi.current u) rfl hp))
  · refine ⟨Nat.lt_of_not_le fun h => ?_, hi.pend u _ tgt A (upd_self _ _ _)⟩
    have := hi.outside u h
    rw [upd_self] at this; cases this
  · obtain ⟨hv, hdone⟩ := sep_lift_right hpost
    exact ⟨hv, hc, r', hi', sep_lift.mpr ⟨hslot, hdone⟩⟩

/-- `task_wp_call` for a body that is a memory operation. -/
theorem task_wp_memory {body : MemM α} {slot : Ptr} {tgt : Tgt} {A : Nat}
    {u : ThreadId} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat} {r : Res}
    (hi : Inv slotOf Done R (upd G u (.task r tgt A false)) m)
    (hp : ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt) r)
    (hslot : slotOf tgt = some slot)
    (hbody : FTTriple (Cap tgt) body (fun v => ⟪R v⟫ ⋆ Done tgt v))
    (hs : ∀ v, R v → (Enc.encode v).size = Enc.size α)
    (hal : Future.align α % Enc.align α = 0) :
    (proto slotOf Cap Done R).WP u
      (ConcM.liftMem body >>= fun v => ConcM.liftMem (Future.complete slot v))
      ((proto slotOf Cap Done R).QKid u) G { m with current := u } n :=
  task_wp_call hi hp hslot (CTriple.liftMem hbody) hs hal

/-- An async call with an owned capture, stored in owned bytes, then awaited or canceled. The scheduling
choice is internal. Both branches return the specified value and the consumed future's
bytes to an arbitrary continuation. The caller retains its unshared frame. -/
theorem wp_async_capture {β : Type} {s : σ} {policy : SpawnPolicy} {io : Io}
    {mk : Ptr → Tgt} {body : ConcM Tgt α} {finish : CM Tgt σ α} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {M C : FAssn} {D : α → FAssn} {p : Ptr} {A S : Nat} {K : BlockKind}
    {bs : Array Byte} {cont : α × σ → ConcM Tgt β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Done R (upd G 0 (.main r [])) m)
    (hr : ((M ⋆ up (bytesAt p A S K bs)) ⋆ C) r) (hM : M.Unshared)
    (hslot : ∀ slot, slotOf (mk slot) = some slot)
    (hcap : ∀ slot, C = Cap (mk slot)) (hdone : ∀ slot v, Done (mk slot) v = D v)
    (hop : finish = awaitC io p ∨ finish = cancelC io p)
    (hbody : ∀ G' m' d, Inv slotOf Done R (upd G' 0 (.main r [])) m' →
      m'.current = 0 →
      (proto slotOf Cap Done R).WP 0 body
        (fun v G'' m'' _ => R v ∧ m''.current = 0 ∧ ∃ r', Inv slotOf Done R (upd G'' 0 (.main r' [])) m'' ∧
          ((M ⋆ D v) ⋆ up (bytesAt p A S K bs)) r') (upd G' 0 (.main r [])) m' d)
    (ha : (A + p.off.toNat) % Future.align α = 0)
    (hs : bs.size = Future.size α) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : ∀ v, R v → Enc.decode (Enc.encode v) = (pure v : Result α))
    (hcons : ∀ v, R v → (Enc.decode (Enc.encode ({ task := none, result := some v } : Future α)) :
      Result (Future α)) = pure { task := none, result := some v })
    (hzero : Enc.size α = 0 → ∃ w : α, Enc.decode #[] = (pure w : Result α))
    (hcont : ∀ v G' m' n' r', R v →
      Inv slotOf Done R (upd G' 0 (.main r' [])) m' →
      m'.current = 0 →
      ((M ⋆ D v) ⋆ up (bytesAt p A S K (Enc.encode ({ task := none, result := some v } : Future α)))) r' →
      (proto slotOf Cap Done R).WP 0
        (cont (v, s)) Q G' m' n') :
    (proto slotOf Cap Done R).WP 0
      (((asyncWithPolicyC policy mk body : CM Tgt σ (Future α)).run s)
        >>= fun f => ((liftM (store (Future.align α) p f.1) : CM Tgt σ Unit).run f.2)
        >>= fun z => (finish.run z.2) >>= cont) Q G m n := by
  refine WP.bind (wp_async_from hi hr hal8 hslot (fun slot _ h => by rw [← hcap slot]; exact h) ?_ ?_)
  · intro slot B c G₁ m₁ k r₁ hi₁ hc hpart
    have ho' := hi₁.own
    have hst := storeFutureBytes_tt (S := S) ha hs (pending_size slot) hK
    refine WP.bind (WP.liftM_fowned ((hst.frameL (R := M)).frame
      (R := headCells α slot B c)) ho' hc (Array.getElem?_eq_some_iff.mp hi₁.t0).1
      (by rw [ownOf_main]; exact hpart) fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    have hsh := (hM.sep (Unshared.up (bytesAt p A S K
      (Enc.encode ({ task := some slot, result := none } : Future α))))).sep
        (show (headCells α slot B c).Unshared from (Unshared.lift _).sep (Unshared.up _))
    have hload := loadPending_tt (slot := slot) (S := S) (K := K) ha hzero
    have hstore := fun w => storeFuture_tt (S := S) ha (pending_size slot)
      (FutureProto.consumed_size (hsize w)) hK
    refine WP.bind ?_
    rcases hop with rfl | rfl
    case' inl =>
      refine wp_await_task_from (tgt := mk slot) (Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂
        hsh (by simp) (hslot slot) hal8 hal (fun w hw => ⟨hsize w, hdecode w hw⟩)
        hload hstore ?_
    case' inr =>
      refine wp_cancel_task_from (tgt := mk slot) (Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂
        hsh (by simp) (hslot slot) hal8 hal (fun w hw => ⟨hsize w, hdecode w hw⟩)
        hload hstore ?_
    all_goals
      intro w G₃ m₃ k₃ r₃ hw hi₃ hc₃ h₃
      simp at hi₃
      rw [hdone] at h₃
      exact hcont w G₃ m₃ k₃ r₃ hw hi₃ hc₃ h₃
  · intro G₀ m₀ d hi₀ hc₀
    refine WP.mono (fun v G₁ m₁ k ⟨hv, hc, r₁, hi₁, hpart⟩ => ?_) (hbody G₀ m₀ d hi₀ hc₀)
    have ho' := hi₁.own
    have hsz := FutureProto.consumed_size (hsize v)
    have hst := storeFutureBytes_tt (S := S) ha hs hsz hK
    refine WP.bind (WP.liftM_fowned (hst.frameL (R := M ⋆ D v)) ho' hc
      (Array.getElem?_eq_some_iff.mp hi₁.t0).1 (by rw [ownOf_main]; exact hpart)
      fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    have hld := loadFuture_tt (S := S) (K := K) ha hsz
      (hcons v hv)
    rcases hop with rfl | rfl
    · exact WP.bind (wp_await_consumed_from (v := v) (Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂ hld
        fun m₃ r₃ hi₃ hc₃ h₃ => hcont v _ m₃ k r₃ hv hi₃ hc₃ h₃)
    · exact WP.bind (wp_cancel_consumed_from (v := v) (Inv.mainStep hi₁ ho₂ ht₂) hc₂ hq₂ hld
        fun m₃ r₃ hi₃ hc₃ h₃ => hcont v _ m₃ k r₃ hv hi₃ hc₃ h₃)

/-- A by-value async call stored in owned bytes, then awaited or canceled. The scheduling
choice is internal. Both branches return the specified value and the consumed future's
bytes to an arbitrary continuation. The caller retains its unshared frame. -/
theorem wp_async_value {β : Type} {s : σ} {policy : SpawnPolicy} {io : Io}
    {mk : Ptr → Tgt} {body : ConcM Tgt α} {finish : CM Tgt σ α} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {M : FAssn} {p : Ptr} {A S : Nat} {K : BlockKind}
    {bs : Array Byte} {cont : α × σ → ConcM Tgt β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf (fun _ _ => emp) R (upd G 0 (.main r [])) m)
    (hr : (M ⋆ up (bytesAt p A S K bs)) r) (hM : M.Unshared)
    (hslot : ∀ slot, slotOf (mk slot) = some slot)
    (hop : finish = awaitC io p ∨ finish = cancelC io p)
    (hbody : ∀ G' m' d, Inv slotOf (fun _ _ => emp) R (upd G' 0 (.main r [])) m' →
      m'.current = 0 →
      (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0 body
        (fun v G'' m'' _ => R v ∧ Inv slotOf (fun _ _ => emp) R (upd G'' 0 (.main r [])) m'' ∧
          m''.current = 0) (upd G' 0 (.main r [])) m' d)
    (ha : (A + p.off.toNat) % Future.align α = 0)
    (hs : bs.size = Future.size α) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : ∀ v, R v → Enc.decode (Enc.encode v) = (pure v : Result α))
    (hund : ∀ w : α, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure w : Result α))
    (hnz : Enc.size α ≠ 0)
    (hcont : ∀ v G' m' n' r', R v →
      Inv slotOf (fun _ _ => emp) R (upd G' 0 (.main r' [])) m' →
      m'.current = 0 →
      (M ⋆ up (bytesAt p A S K (Enc.encode ({ task := none, result := some v } : Future α)))) r' →
      (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0
        (cont (v, s)) Q G' m' n') :
    (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0
      (((asyncWithPolicyC policy mk body : CM Tgt σ (Future α)).run s)
        >>= fun f => ((liftM (store (Future.align α) p f.1) : CM Tgt σ Unit).run f.2)
        >>= fun z => (finish.run z.2) >>= cont) Q G m n := by
  refine wp_async_capture (io := io) (D := fun _ => emp) hi (sep_emp.mpr hr) hM hslot
    (fun _ => rfl) (fun _ _ => rfl) hop ?_ ha hs hK hal8 hal hsize hdecode
    (fun v hv => FutureProto.decode_consumed_def (hsize v) (hdecode v hv) hund)
    (fun h => absurd h hnz) ?_
  · intro G' m' d hi' hc'
    exact WP.mono (fun _ _ _ _ ⟨hv, hinv, hc⟩ =>
      ⟨hv, hc, r, hinv, sep_mono_left (fun _ h => sep_emp.mpr h) hr⟩) (hbody G' m' d hi' hc')
  · intro v G' m' n' r' hv hi' hc' hpost
    exact hcont v G' m' n' r' hv hi' hc' (sep_mono_left (fun _ h => sep_emp.mp h) hpost)

/-- A by-value async call stored in owned bytes and awaited there. The scheduling
choice is internal. Both branches return the specified value and the consumed future's
bytes to an arbitrary continuation. The caller retains its unshared frame. -/
theorem wp_async_await_value {β : Type} {s : σ} {policy : SpawnPolicy} {io : Io}
    {mk : Ptr → Tgt} {body : Result α} {v : α} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {r : Res} {M : FAssn} {p : Ptr} {A S : Nat} {K : BlockKind}
    {bs : Array Byte} {cont : α × σ → ConcM Tgt β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf (fun _ _ => emp) (fun w => w = v) (upd G 0 (.main r [])) m)
    (hr : (M ⋆ up (bytesAt p A S K bs)) r) (hM : M.Unshared)
    (hslot : ∀ slot, slotOf (mk slot) = some slot)
    (hbody : body.run = some (.ok v))
    (ha : (A + p.off.toNat) % Future.align α = 0)
    (hs : bs.size = Future.size α) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : Enc.decode (Enc.encode v) = (pure v : Result α))
    (hund : ∀ w : α, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure w : Result α))
    (hnz : Enc.size α ≠ 0)
    (hcont : ∀ G' m' n' r',
      Inv slotOf (fun _ _ => emp) (fun w => w = v) (upd G' 0 (.main r' [])) m' →
      m'.current = 0 →
      (M ⋆ up (bytesAt p A S K (Enc.encode ({ task := none, result := some v } : Future α)))) r' →
      (proto slotOf (fun _ => emp) (fun _ _ => emp) (fun w => w = v)).WP 0
        (cont (v, s)) Q G' m' n') :
    (proto slotOf (fun _ => emp) (fun _ _ => emp) (fun w => w = v)).WP 0
      (((asyncWithPolicyC policy mk (ConcM.liftMem (StateT.lift body)) : CM Tgt σ (Future α)).run s)
        >>= fun f => ((liftM (store (Future.align α) p f.1) : CM Tgt σ Unit).run f.2)
        >>= fun z => ((awaitC io p : CM Tgt σ α).run z.2) >>= cont) Q G m n := by
  refine wp_async_value (io := io) hi hr hM hslot (.inl rfl) ?_ ha hs hK hal8 hal hsize
    (fun w hw => by rw [hw]; exact hdecode) hund hnz ?_
  · intro G₁ m₁ k hi₁ hc
    refine WP.liftMem' (fun _ he => by
      have := MemM.lift_err he; rw [hbody] at this; cases this) fun w m' hw => ?_
    obtain ⟨hrun, rfl⟩ := MemM.lift_ok hw
    rw [hbody] at hrun
    cases hrun
    exact ⟨rfl, rfl, by rw [upd_upd]; exact hi₁, hc⟩
  · intro w G₁ m₁ k r₁ hw
    subst w
    exact hcont G₁ m₁ k r₁

/-- A stored future, indexed by its outstanding table entry. A task may already have
finished by the time we read the handle. Only a join transfers its record back. -/
def Held (slotOf : Tgt → Option Ptr) (R : α → Prop) (p : Ptr) (A S : Nat) (K : BlockKind) :
    Option (ThreadId × Tgt × Nat) → FAssn
  | none => FAssn.ex fun v : α => ⟪R v⟫ ⋆
      up (bytesAt p A S K (Enc.encode ({ task := none, result := some v } : Future α)))
  | some (c, tgt, B) => FAssn.ex fun slot : Ptr => ⟪slotOf tgt = some slot⟫ ⋆
      (up (bytesAt p A S K (Enc.encode ({ task := some slot, result := none } : Future α))) ⋆
        headCells α slot B c)

theorem Held.unshared {p : Ptr} {A S : Nat} {K : BlockKind} {entry : Option (ThreadId × Tgt × Nat)} :
    (Held slotOf R p A S K entry).Unshared := by
  rcases entry with _ | ⟨c, tgt, B⟩
  · exact Unshared.ex fun _ => (Unshared.lift _).sep (Unshared.up _)
  · exact Unshared.ex fun _ => (Unshared.lift _).sep
      ((Unshared.up _).sep ((Unshared.lift _).sep (Unshared.up _)))

/-- Store a by-value async result in owned bytes. The continuation may spawn more tasks
or consume earlier handles. An eager call leaves the outstanding table unchanged. -/
theorem wp_async_store {β : Type} {s : σ} {policy : SpawnPolicy} {mk : Ptr → Tgt}
    {body : Result α} {v : α} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat}
    {r : Res} {tk : List (ThreadId × Tgt × Nat)} {M : FAssn} {p : Ptr} {A S : Nat}
    {K : BlockKind} {bs : Array Byte} {cont : Unit × σ → ConcM Tgt β}
    {Q : β → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf (fun _ _ => emp) R (upd G 0 (.main r tk)) m)
    (hr : (M ⋆ up (bytesAt p A S K bs)) r)
    (hslot : ∀ slot, slotOf (mk slot) = some slot)
    (hbody : body.run = some (.ok v)) (hv : R v)
    (ha : (A + p.off.toNat) % Future.align α = 0)
    (hs : bs.size = Future.size α) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hsize : (Enc.encode v).size = Enc.size α)
    (hcont : ∀ (entry : Option (ThreadId × Tgt × Nat)) G' m' n' r',
      Inv slotOf (fun _ _ => emp) R (upd G' 0 (.main r' (entry.toList ++ tk))) m' →
      m'.current = 0 → (M ⋆ Held slotOf R p A S K entry) r' →
      (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0
        (cont ((), s)) Q G' m' n') :
    (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0
      (((asyncWithPolicyC policy mk (ConcM.liftMem (StateT.lift body)) : CM Tgt σ (Future α)).run s)
        >>= fun f => ((liftM (store (Future.align α) p f.1) : CM Tgt σ Unit).run f.2)
        >>= cont) Q G m n := by
  refine WP.bind (wp_async_from hi (sep_emp.mpr hr) hal8 hslot (fun _ _ h => h) ?_ ?_)
  · intro slot B c G₁ m₁ k r₁ hi₁ hc hpart
    have ho' := hi₁.own
    have hst := storeFutureBytes_tt (S := S) ha hs (pending_size slot) hK
    refine WP.bind (WP.liftM_fowned ((hst.frameL (R := M)).frame
      (R := headCells α slot B c)) ho' hc (Array.getElem?_eq_some_iff.mp hi₁.t0).1
      (by rw [ownOf_main]; exact hpart) fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    exact hcont (some (c, mk slot, B)) G₁ m₂ k r₂ (Inv.mainStep hi₁ ho₂ ht₂) hc₂
      (sep_mono_right (fun _ h => ⟨slot, sep_lift.mpr ⟨hslot slot, h⟩⟩) (sep_assoc hq₂))
  · intro G₁ m₁ k hi₁ hc
    refine WP.liftMem' (fun _ he => by
      have := MemM.lift_err he; rw [hbody] at this; cases this) fun w m' hw => ?_
    obtain ⟨hrun, rfl⟩ := MemM.lift_ok hw
    rw [hbody] at hrun
    cases hrun
    refine ⟨rfl, ?_⟩
    have ho' := hi₁.own
    have hst := storeFutureBytes_tt (S := S) ha hs (FutureProto.consumed_size hsize) hK
    refine WP.bind (WP.liftM_fowned (hst.frameL (R := M)) ho' hc
      (Array.getElem?_eq_some_iff.mp hi₁.t0).1 (by rw [ownOf_main]; exact hr)
      fun _ m₂ r₂ _ ho₂ hq₂ hc₂ ht₂ => ?_)
    exact hcont none _ m₂ k r₂ (by rw [upd_upd]; exact Inv.mainStep hi₁ ho₂ ht₂) hc₂
      (sep_mono_right (fun _ h => ⟨v, sep_lift.mpr ⟨hv, h⟩⟩) hq₂)

/-- Removing one task by ID preserves both sides of the table. -/
theorem Inv.filter_entry {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    {xs ys : List (ThreadId × Tgt × Nat)} {c : ThreadId} {tgt : Tgt} {B : Nat}
    (hi : Inv slotOf Done R (upd G 0 (.main r (xs ++ (c, tgt, B) :: ys))) m) :
    (xs ++ (c, tgt, B) :: ys).filter (·.1 != c) = xs ++ ys := by
  obtain ⟨_, _, _, h0, -, -, hn⟩ := hi.main
  rw [upd_self] at h0
  cases h0
  rw [List.map_append, List.map_cons] at hn
  obtain ⟨_, hy, hd⟩ := List.nodup_append.mp hn
  have hx : c ∉ xs.map Prod.fst := fun h => hd c h c (by simp) rfl
  have hy' : c ∉ ys.map Prod.fst := (List.nodup_cons.mp hy).1
  have keep : ∀ zs : List (ThreadId × Tgt × Nat), c ∉ zs.map Prod.fst →
      zs.filter (·.1 != c) = zs := by
    intro zs hz
    exact List.filter_eq_self.mpr fun z h => bne_iff_ne.mpr fun e =>
      hz (List.mem_map.mpr ⟨z, h, e⟩)
  simp [List.filter_append, keep xs hx, keep ys hy']

/-- Consume any held handle, preserving all other handles in the frame and table. -/
theorem wp_await_held {s : σ} {io : Io} {entry : Option (ThreadId × Tgt × Nat)}
    {xs ys : List (ThreadId × Tgt × Nat)} {G : ThreadId → Gh Tgt} {m : Mem} {n : Nat}
    {r : Res} {M : FAssn} {p : Ptr} {A S : Nat} {K : BlockKind}
    {Q : α × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf (fun _ _ => emp) R (upd G 0 (.main r (xs ++ (entry.toList ++ ys)))) m)
    (hc : m.current = 0) (hr : (M ⋆ Held slotOf R p A S K entry) r) (hM : M.Unshared)
    (ha : (A + p.off.toNat) % Future.align α = 0) (hK : K ≠ .constGlobal)
    (hal8 : Future.align α % 8 = 0) (hal : Future.align α % Enc.align α = 0)
    (hsize : ∀ w : α, (Enc.encode w).size = Enc.size α)
    (hdecode : ∀ v, R v → Enc.decode (Enc.encode v) = (pure v : Result α))
    (hund : ∀ w : α, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure w : Result α))
    (hnz : Enc.size α ≠ 0)
    (hQ : ∀ v G' m' n' r', R v →
      Inv slotOf (fun _ _ => emp) R (upd G' 0 (.main r' (xs ++ ys))) m' →
      m'.current = 0 →
      (M ⋆ up (bytesAt p A S K (Enc.encode ({ task := none, result := some v } : Future α)))) r' →
      Q (v, s) G' m' n') :
    (proto slotOf (fun _ => emp) (fun _ _ => emp) R).WP 0
      ((awaitC io p : CM Tgt σ α).run s) Q G m n := by
  rcases entry with _ | ⟨c, tgt, B⟩
  · obtain ⟨v, h⟩ := sep_ex.mp (sep_comm hr)
    obtain ⟨hv, hp⟩ := sep_lift_right (sep_comm h)
    exact wp_await_consumed_from hi hc hp
      (loadFuture_tt ha (FutureProto.consumed_size (hsize v))
        (FutureProto.decode_consumed_def (hsize v) (hdecode v hv) hund))
      fun m' r' hi' hc' h' => hQ v G m' n r' hv hi' hc' h'
  · obtain ⟨slot, h⟩ := sep_ex.mp (sep_comm hr)
    obtain ⟨hsl, hp⟩ := sep_lift_right (sep_comm h)
    have he := Inv.filter_entry (xs := xs) (ys := ys) (c := c) (tgt := tgt) (B := B) hi
    refine wp_await_task_from (tgt := tgt) hi hc (sep_assoc' hp)
      ((hM.sep (Unshared.up _)).sep ((Unshared.lift _).sep (Unshared.up _)))
      (by simp) hsl hal8 hal (fun w hw => ⟨hsize w, hdecode w hw⟩)
      (loadPending_tt ha (fun h => absurd h hnz))
      (fun w => storeFuture_tt ha (pending_size slot) (FutureProto.consumed_size (hsize w)) hK)
      fun w G' m' k r' hw hi' hc' hp' => ?_
    simp only [Option.toList_some, List.cons_append, List.nil_append, he] at hi'
    exact hQ w G' m' k r' hw hi' hc' (sep_mono_left (fun _ h => sep_emp.mp h) hp')

end FutureS
end Zig
