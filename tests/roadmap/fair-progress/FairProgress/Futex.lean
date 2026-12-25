import ZigLean.Conc.Call
import ZigLean.Conc.Fair

/-!
# A futex wait that returns without a wake

The model lets a futex wait that would sleep return spuriously instead (THR-05). `futex_starves`:
with an oracle that is not fair, a waiter whose waits return early keeps the thread that would wake it from ever
running. `lone_never`, `lone_weakFair`: a waiter that nobody wakes keeps running under a weakly fair
oracle and never returns, so a spurious return must not count as progress.
-/

namespace Zig.FutexCx
open Zig Zig.Sched

/-! ## The client -/

abbrev w : Ptr := ⟨some 0, 0⟩
def m0 : Mem := Mem.ofGlobals Placement.fresh [(Enc.encode (0 : BitVec 32), 4, .global)]
abbrev env : Env := ⟨.any, .available⟩

/-- Publish: the step count is the flag (its read is always the newest), the word is the futex. -/
def publish : MemM Unit := do Zig.tick; atomicStoreAt 0 .release 4 w (1 : BitVec 32)

/-- Wait at the futex until the flag is set, however the wait returns. -/
def waiter : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => if m.ticks = 0 then .sync (.wait w 0 false) m fun _ m' => waiter n m'
    else .leaf (some (.ok ((), m)))

def main : ConcM Unit Unit :=
  ConcM.sync (.spawn ()) >>= fun _ => ConcM.sync .yield >>= fun _ => ConcM.liftMem publish >>= fun _ =>
    ConcM.sync (.wake w 1) >>= fun _ => ConcM.join 1

abbrev dispatch : Unit → ConcM Unit Unit := fun _ => waiter

/-! ## Steps on concrete memories -/

def after {α : Type} (x : MemM α) (m : Mem) : Mem :=
  match (x.run m).run with | some (.ok (_, m')) => m' | _ => m
def look : MemM Bool := Thread.futexWait w 0 false
abbrev cur (m : Mem) (c : ThreadId) : Mem := { m with current := c }
def P1 : Mem := after Thread.fork m0
def P1s : Mem := after look (cur P1 1)

/-- The step `x` on `m` returns a value that satisfies `f`. -/
def okB {α : Type} (x : MemM α) (m : Mem) (f : α → Bool) : Bool :=
  match (x.run m).run with | some (.ok (a, _)) => f a | _ => false

theorem run_after {α : Type} {x : MemM α} {m : Mem} {f : α → Bool} (h : okB x m f = true) :
    ∃ a, (x.run m).run = some (.ok (a, after x m)) ∧ f a = true := by
  unfold okB at h
  unfold after
  split at h
  · rename_i a m' hr; rw [hr]; exact ⟨a, rfl, h⟩
  · cases h

theorem run_bool {x : MemM Bool} {m : Mem} {b : Bool} (h : okB x m (· == b) = true) :
    (x.run m).run = some (.ok (b, after x m)) := by
  obtain ⟨a, ha, he⟩ := run_after h; rw [ha, eq_of_beq he]
theorem run_unit {x : MemM Unit} {m : Mem} (h : okB x m (fun _ => true) = true) :
    (x.run m).run = some (.ok ((), after x m)) := by
  obtain ⟨a, ha, -⟩ := run_after h; exact ha

theorem s_fork : (Thread.fork.run (cur m0 0)).run = some (.ok (1, P1)) := by
  obtain ⟨a, ha, he⟩ := run_after (x := Thread.fork) (m := cur m0 0) (f := fun a => a == 1)
    (by decide +kernel)
  rw [ha, eq_of_beq he]; rfl
theorem s_P1 : (look.run (cur P1 1)).run = some (.ok (true, P1s)) := run_bool (by decide +kernel)

/-- The oracle that picks option `1` whenever there is one: the second ready thread, and the
spurious return of every wait that would sleep. -/
def ones : Nat → Nat := fun _ => 1

/-! ## A returning waiter can starve the thread it waits for -/

/-- `main` waits at its yield, the thread at `op`. -/
def two (a b : Nat) (km : Unit → Mem → CoN Unit (Unit × Mem) a) (op : SyncOp Unit) (c st : Nat) (tr : Array Nat)
    (kk : op.Resp → Mem → CoN Unit (Unit × Mem) b) : State Unit Unit :=
  { main := .paused ⟨a, .yield, km⟩, kids := #[.paused ⟨b, op, kk⟩], mem := cur P1 c, step := st, trace := tr }

/-- No thread but `main`: the ready array of an empty `kids`. -/
theorem fm0 {α β : Type} (f : α × Nat → Option β) :
    Array.filterMap f (#[] : Array α).zipIdx 0 0 = #[] := rfl

theorem P1_ticks : P1.ticks = 0 := by decide +kernel
theorem P1_waiters : P1.waiters = #[] := by
  have : P1.waiters.size = 0 := by decide +kernel
  exact Array.eq_empty_of_size_eq_zero this

theorem waiter_P1 (n : Nat) (c : ThreadId) : waiter (n + 1) (cur P1 c) =
    .sync (.wait w 0 false) (cur P1 c) fun _ m' => waiter n m' := by
  simp [waiter, P1_ticks]

theorem go_yield (a km c st tr) : ∀ g b, (go env dispatch ones g
    (two a b km .yield c st tr fun _ m => waiter b m)).1 = none ∧
    ∀ c st tr, (go env dispatch ones g
      (two a b km (.wait w 0 false) c st tr fun _ m => waiter b m)).1 = none := by
  intro g
  induction g with
  | zero => intro b; exact ⟨rfl, fun _ _ _ => rfl⟩
  | succ g ih =>
    intro b
    have hs : ∀ c, ((Thread.futexWait w 0 false).run { cur P1 c with current := 1 }).run =
        some (.ok (true, P1s)) := fun c => s_P1
    have hs := hs 0
    simp [P1_waiters, P1_ticks] at hs
    constructor
    · rw [go_succ]
      cases b with
      | zero => simp [next, nextWith, two, State.ready, State.choose, canGo, turnTrace, settle, ones, waiter, outOf]
      | succ b =>
        have : next env dispatch ones g (two a (b + 1) km .yield c st tr fun _ m => waiter (b + 1) m) =
            .inl (1, two a b km (.wait w 0 false) 1 (st + 1) (tr.push 2) fun _ m => waiter b m) := by
          simp [next, nextWith, two, State.ready, State.choose, canGo, turnTrace, settle, ones,
            show waiter (b + 1) { P1 with current := 1 } = _ from waiter_P1 b 1]
        rw [this]; exact (ih b).2 _ _ _
    · intro c st tr
      rw [go_succ]
      cases b with
      | zero =>
        simp [next, nextWith, two, State.ready, State.choose, canGo, turnTrace, settle, ones, waiter, outOf,
          P1_waiters, P1_ticks, State.onMem, hs, spuriousWake]
      | succ b =>
        have hwt : ∀ m : Mem, m.ticks = 0 → waiter (b + 1) m =
            .sync (.wait w 0 false) m fun _ m' => waiter b m' := fun m h => by simp [waiter, h]
        have : next env dispatch ones g (two a (b + 1) km (.wait w 0 false) c st tr fun _ m => waiter (b + 1) m) =
            .inl (1, two a b km (.wait w 0 false) 1 (st + 2) ((tr.push 2).push 2) fun _ m => waiter b m) := by
          simp [next, nextWith, two, State.ready, State.choose, canGo, turnTrace, settle, ones,
            P1_waiters, State.onMem, hs, spuriousWake,
            hwt, P1_ticks]
        rw [this]; exact (ih b).2 _ _ _

/-- **Fairness is needed**: when the oracle always runs the waiting thread and ends each of its
waits early, `main` never runs again, and no fuel gives a result. -/
theorem futex_starves (F : Nat) : (run env dispatch F ones main m0).run = none := by
  show (runTrace env dispatch F ones main m0).1 = none
  match F with
  | 0 => rfl
  | F + 1 =>
    have hst : start main m0 (F + 1) = some
        { main := .paused ⟨F, .spawn (), fun r m => (CoN.leaf (some (.ok (r, m)))).bind fun (a, m) k =>
            (ConcM.sync .yield >>= fun _ => ConcM.liftMem publish >>= fun _ =>
              ConcM.sync (.wake w 1) >>= fun _ => ConcM.join 1 : ConcM Unit Unit) k m⟩,
          kids := #[], mem := cur m0 0, step := 0, trace := #[] } := rfl
    rw [runTrace_of_start hst]
    match F with
    | 0 =>
      rw [go_succ]
      simp [next, nextWith, State.ready, State.choose, canGo, turnTrace, settle, ones, State.spawnOutcome, fm0,
        State.onMem, show (Thread.fork.run { m0 with current := 0 }).run = _ from s_fork,
        CoN.bind, bind, Except.bind, ConcM.sync, outOf]
    | F + 1 =>
      rw [go_succ]
      have : ∃ km tr, next env dispatch ones (F + 1)
          { main := .paused ⟨F + 1, .spawn (), fun r m => (CoN.leaf (some (.ok (r, m)))).bind fun (a, m) k =>
              (ConcM.sync .yield >>= fun _ => ConcM.liftMem publish >>= fun _ =>
                ConcM.sync (.wake w 1) >>= fun _ => ConcM.join 1 : ConcM Unit Unit) k m⟩,
            kids := #[], mem := cur m0 0, step := 0, trace := #[] } =
          .inl (0, two F (F + 1) km .yield 0 1 tr fun _ m => waiter (F + 1) m) := by
        simp [next, nextWith, State.ready, State.choose, canGo, turnTrace, settle, ones, State.spawnOutcome, fm0,
          State.onMem, show (Thread.fork.run { m0 with current := 0 }).run = _ from s_fork,
          CoN.bind, bind, ConcM.sync, two]
        all_goals first | exact ⟨_, _, rfl, rfl⟩ | exact ⟨_, _, rfl⟩ | exact ⟨_, rfl⟩
      obtain ⟨km, tr, h⟩ := this
      rw [h]
      exact (go_yield _ _ _ _ _ _ _).1

/-! ## A wait that only returns spuriously is no progress -/

/-- One thread that waits at the futex forever; nobody wakes it. -/
def lone : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => .sync (.wait w 0 false) m fun _ m' => lone n m'

def loneAt (d st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨d, .wait w 0 false, fun _ m => lone d m⟩, kids := #[], mem := cur m0 0,
    step := st, trace := tr }

theorem s_m0 : (look.run (cur m0 0)).run = some (.ok (true, after look (cur m0 0))) :=
  run_bool (by decide +kernel)

theorem loneAt_ready (d st tr) : (loneAt d st tr).ready = #[0] := by
  have : m0.waiters = #[] := Array.eq_empty_of_size_eq_zero (by decide +kernel)
  simp [loneAt, State.ready, canGo, this, fm0]

theorem next_lone (g d st tr) : next env dispatch ones g (loneAt (d + 1) st tr) =
    .inl (0, loneAt d (st + 2) ((tr.push 1).push 2)) := by
  have h := s_m0
  have h : ((Thread.futexWait w 0 false).run { cur m0 0 with current := 0 }).run = _ := h
  simp at h
  simp only [next, nextWith, loneAt_ready]
  simp [loneAt, State.choose, turnTrace, State.onMem, h, ones, spuriousWake, settle, lone]

theorem next_lone0 (g st tr) : ∃ t, next env dispatch ones g (loneAt 0 st tr) = .inr (none, t) := by
  have h := s_m0
  have h : ((Thread.futexWait w 0 false).run { cur m0 0 with current := 0 }).run = _ := h
  simp at h
  simp only [next, nextWith, loneAt_ready]
  simp [loneAt, State.choose, turnTrace, State.onMem, h, ones, spuriousWake, settle, lone, outOf]

theorem lone_go : ∀ g d st tr, (go env dispatch ones g (loneAt d st tr)).1 = none := by
  intro g
  induction g with
  | zero => intros; rfl
  | succ g ih =>
    intro d st tr
    rw [go_succ]
    cases d with
    | zero => obtain ⟨t, h⟩ := next_lone0 g st tr; rw [h]
    | succ d => rw [next_lone]; exact ih _ _ _

theorem lone_start (n : Nat) : start lone m0 (n + 1) = some (loneAt n 0 #[]) := rfl

/-- No fuel gives a result, although every wait returns. -/
theorem lone_never (F : Nat) : (run env dispatch F ones lone m0).run = none := by
  show (runTrace env dispatch F ones lone m0).1 = none
  match F with
  | 0 => rfl
  | F + 1 => rw [runTrace_of_start (lone_start F)]; exact lone_go _ _ _ _

theorem stateAt_lone : ∀ j g d st tr f s, stateAt env dispatch ones g (loneAt d st tr) j = some (f, s) →
    ∃ d st tr, s = loneAt d st tr := by
  intro j
  induction j with
  | zero => intro g d st tr f s h; simp only [stateAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨_, _, _, h.2.symm⟩
  | succ j ih =>
    intro g d st tr f s h
    cases g with
    | zero => simp [stateAt] at h
    | succ g =>
      simp only [stateAt] at h
      cases d with
      | zero => obtain ⟨t, hn⟩ := next_lone0 g st tr; rw [hn] at h; cases h
      | succ d => rw [next_lone] at h; exact ih _ _ _ _ _ _ h

/-- The schedule is weakly fair: the one thread is ready and runs at every turn. -/
theorem lone_weakFair : WeakFair env dispatch lone m0 ones := by
  intro t i
  refine ⟨i, fun F h => ?_⟩
  obtain ⟨s, hs, ht⟩ := h i (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨i, Nat.le_refl _, Nat.le_refl _, s, hs, ?_⟩
  have : ∃ d st tr, s = loneAt d st tr := by
    unfold turnState at hs
    cases F with
    | zero =>
      have := turnState_lt (env := env) (dispatch := dispatch) (o := ones) (main := lone) (m0 := m0)
        (F := 0) (j := i) (s := s) hs
      omega
    | succ F =>
      rw [lone_start] at hs
      simp only [Option.bind_some] at hs
      split at hs
      · rename_i f s' heq; cases hs; exact stateAt_lone _ _ _ _ _ _ _ heq
      · cases hs
  obtain ⟨d, st, tr, rfl⟩ := this
  rw [loneAt_ready] at ht
  obtain rfl : t = 0 := by simpa using ht
  simp [State.pick, loneAt_ready, Nat.mod_one]

end Zig.FutexCx
