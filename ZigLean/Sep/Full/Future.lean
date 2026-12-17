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
  FAssn.ex fun b : BlockId => ⟪slot.block = some b ∧ slot.off = 0⟫ ⋆
    (bext b (Future.size α) .heap ⋆ known b A)

/-- A task's part: its record's result bytes and the record's extent (`recExt`); before
completion the result bytes are undefined and it holds its capture; after, they hold a result
that satisfies `R`, and the capture is at its end state. -/
variable (slotOf : Tgt → Option Ptr) (Cap : Tgt → FAssn) (Done : Tgt → α → FAssn) (R : α → Prop)

def TaskA (tgt : Tgt) (A : Nat) : Bool → FAssn
  | false => FAssn.ex fun slot : Ptr => ⟪slotOf tgt = some slot⟫ ⋆
      ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt)
  | true => FAssn.ex fun slot : Ptr => FAssn.ex fun v : α =>
      ⟪slotOf tgt = some slot ∧ R v⟫ ⋆
        ((resCells α slot A (resDone v) ⋆ recExt α slot A) ⋆ Done tgt v)

/-- **The full extent comes back at the join**: a task's part, pending or completed, holds its
record's whole extent; the join (`FOwned.join`) gives the task's part to the spawner, whose
`free` of the record needs exactly that extent. -/
variable {slotOf Cap Done R} in
theorem TaskA.ext {tgt : Tgt} {A : Nat} {d : Bool} {r : Res}
    (h : TaskA slotOf Cap Done R tgt A d r) : ∃ slot b, slotOf tgt = some slot ∧
      slot.block = some b ∧ slot.off = 0 ∧ ∃ F : FAssn, (bext b (Future.size α) .heap ⋆ F) r := by
  cases d with
  | false =>
    obtain ⟨slot, hs⟩ := h
    obtain ⟨hsl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, hcap⟩ := sep_lift.mp hs
    obtain ⟨⟨hpb, h0⟩, he⟩ := sep_lift.mp hb
    exact ⟨slot, b, hsl, hpb, h0, (Within.refl (bext b (Future.size α) .heap)).sepL.sepR.sepL _
      ⟨_, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, he⟩, hcap⟩⟩
  | true =>
    obtain ⟨slot, v, hs⟩ := h
    obtain ⟨⟨hsl, -⟩, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, b, hb⟩, hcap⟩ := sep_lift.mp hs
    obtain ⟨⟨hpb, h0⟩, he⟩ := sep_lift.mp hb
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
  tasks : ∀ u r tgt A d, G u = .task r tgt A d → 0 < u ∧ TaskA slotOf Cap Done R tgt A d r
  main : ∃ r tk, G 0 = .main r tk ∧ Pending G m tk
  outside : ∀ u, m.threads.size ≤ u → G u = .none

/-- The protocol, in strict mode: a task starts with a target that has a record, and ends
completed. -/
def proto : Proto Tgt (Gh Tgt) where
  inv := Inv slotOf Cap Done R
  init tgt g := (slotOf tgt).isSome ∧ ∃ r A, g = .task r tgt A false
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
    {tk : List (ThreadId × Tgt)} (hi : Inv slotOf Cap Done R (upd G 0 (.main r tk)) m)
    (ho : FOwned (upd (ownOf (upd G 0 (.main r tk)) m) 0 r') rO m')
    (ht : m'.threads = m.threads) :
    Inv slotOf Cap Done R (upd G 0 (.main r' tk)) m' := by
  have e : ownOf (upd G 0 (.main r' tk)) m' = upd (ownOf (upd G 0 (.main r tk)) m) 0 r' := by
    rw [ownOf_upd ht (joinedB_zero m)]
    funext w
    by_cases hw : w = 0
    · subst hw; simp [upd, Gh.res]
    · simp only [upd, hw, ↓reduceIte, ownOf]
  refine ⟨⟨rO, by rw [e]; exact ho⟩, ht ▸ hi.t0, fun x hx => hi.spawner0 x (ht ▸ hx),
    fun u r₁ tgt A d hu => ?_, ?_, fun u hu => ?_⟩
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

/-- At a stop of `main` with the ghost value `.main r tk`, the invariant at its resumption is
again `main`'s context. -/
theorem Inv.resume {G₁ : ThreadId → Gh Tgt} {m : Mem} {r : Res} {tk : List (ThreadId × Tgt)}
    (hg : G₁ 0 = .main r tk) (hi : Inv slotOf Cap Done R G₁ m) : Inv slotOf Cap Done R (upd G₁ 0 (.main r tk)) m := by
  rw [← hg, upd_same]; exact hi

/-- Every thread record is `main`'s: a task's handles are all consumed (`QKid`'s `joinedAll`). -/
theorem Inv.joinedAll_task {G : ThreadId → Gh Tgt} {m : Mem} {u : ThreadId} (hi : Inv slotOf Cap Done R G m)
    (hu : 0 < u) : joinedAll u m :=
  fun r hr hs => absurd ((hi.spawner0 r hr).1.symm.trans hs) (Nat.ne_of_lt hu)

/-- With no pending future every handle of `main` is consumed (`run_safe`'s `joinedAll 0`). -/
theorem Inv.joinedAll_main {G : ThreadId → Gh Tgt} {m : Mem} {r : Res}
    (hi : Inv slotOf Cap Done R (upd G 0 (.main r [])) m) : joinedAll 0 m := by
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
theorem Inv.keep {G : ThreadId → Gh Tgt} {m m' : Mem} (hi : Inv slotOf Cap Done R G m)
    (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hf : m'.footprint = m.footprint)
    (hx : m.Aux m' := by exact ⟨rfl, rfl, rfl, rfl⟩) : Inv slotOf Cap Done R G m' := by
  have hjb : joinedB m' = joinedB m := by funext u; unfold joinedB; rw [ht]
  have hown : ownOf G m' = ownOf G m := by funext u; unfold ownOf; rw [hjb]
  obtain ⟨rO, ho⟩ := hi.own
  obtain ⟨r, tk, h0, hp⟩ := hi.main
  exact ⟨⟨rO, by rw [hown]; exact ho.keep hb ha ht hc hf hx⟩, ht ▸ hi.t0,
    fun x hx' => hi.spawner0 x (ht ▸ hx'), hi.tasks, ⟨r, tk, h0, hp.of_threads ht⟩,
    fun u hu => hi.outside u (ht ▸ hu)⟩

/-- The thread that runs changes nothing of the invariant. -/
theorem Inv.current {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Cap Done R G m) (t : ThreadId) :
    Inv slotOf Cap Done R G { m with current := t } :=
  hi.keep rfl rfl rfl rfl rfl

/-- Cancelation requests are no resource: a change of them keeps the invariant. -/
theorem Inv.cancels {G : ThreadId → Gh Tgt} {m : Mem} (hi : Inv slotOf Cap Done R G m) (cs : Array ThreadId) :
    Inv slotOf Cap Done R G { m with cancels := cs } :=
  hi.keep rfl rfl rfl rfl rfl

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
    (Future.takeCancel.run m).run = some (.ok (if m.cancels.contains m.current = true then
      (.error "Canceled", { m with cancels := m.cancels.erase m.current }) else (.ok (), m))) := by
  unfold Future.takeCancel
  by_cases hc : m.cancels.contains m.current = true <;>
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
      Inv slotOf Cap Done R (upd G u (.task r tgt A false)) m ∧
      ((resCells α slot A (resPending α) ⋆ recExt α slot A) ⋆ Cap tgt) r := by
  obtain ⟨-, r, A, rfl⟩ := hg
  obtain ⟨-, slot, hs⟩ := hi.tasks u r tgt A false hgu
  obtain ⟨hsl, hp⟩ := sep_lift.mp hs
  exact ⟨r, A, slot, rfl, hsl, by rw [← hgu, upd_same]; exact hi, hp⟩

variable {σ : Type}

/-- **`Io.checkCancel` in thread `t`** (strict): a stop with `t`'s ghost value `g`, then the
cancelation point, which throws nothing: `error.Canceled` if a request was outstanding, else
nothing. The thread goes on with its ghost value (its part does not change). -/
theorem wp_checkCancel {t : ThreadId} {g : Gh Tgt} {io : Io} {s : σ} {G : ThreadId → Gh Tgt}
    {m : Mem} {n : Nat} {Q : Except ErrName Unit × σ → (ThreadId → Gh Tgt) → Mem → Nat → Prop}
    (hi : Inv slotOf Cap Done R (upd G t g) m)
    (hQ : ∀ c G₁ m₁ k, (c = .ok () ∨ c = .error "Canceled") → Inv slotOf Cap Done R (upd G₁ t g) m₁ →
      m₁.current = t → Q (c, s) G₁ m₁ k) :
    (proto slotOf Cap Done R).WP t ((checkCancelC io : CM Tgt σ (Except ErrName Unit)).run s) Q G m n := by
  unfold checkCancelC
  simp only [StateT.run_bind, StateT.run_lift]
  refine WP.bind (WP.bind (WP.map (WP.sync (fun k _ => ⟨g, hi, fun G₁ m₁ hg hi₁ _ =>
    WP.pure' ?_⟩))))
  refine WP.callMC (fun e he => (takeCancel_noErr he).elim) fun c m₂ ht => ?_
  obtain ⟨hc, cs, rfl⟩ := takeCancel_cases ht
  have hi₂ : Inv slotOf Cap Done R (upd G₁ t g) m₁ := by rw [← hg, upd_same]; exact hi₁
  exact ⟨rfl, hQ c G₁ _ k hc ((hi₂.current t).cancels cs) rfl⟩

end FutureS
end Full
end Zig
