import ZigLean.Conc.Sched
import ZigLean.Conc.Call
import ZigLean.Conc.Progress
import ZigLean.Sep.Sync.IoFutexHand

/-!
# A canceled `Io.Group` task (C05): the client

The shape of this client is that of generated code for

```zig
fn worker(io: Io, status: *u32, done: *u32) Io.Cancelable!void {
    for (0..3) |i| {
        // A cancelation point that does not block: the word holds 0, not 7.
        io.futexWait(u32, status, 7) catch |err| {
            status.* = 2; // canceled
            return err;
        };
        done.* = @intCast(i + 1);
    }
    status.* = 1; // completed
}

pub fn cancelClient(io: Io, gpa: Allocator) !struct { u32, u32 } {
    const status = try gpa.create(u32); status.* = 0;
    const done = try gpa.create(u32); done.* = 0;
    var g: Io.Group = .init;
    g.async(io, worker, .{ io, status, done });
    std.atomic.spinLoopHint(); // the task may run before the cancelation
    g.cancel(io);
    const r = .{ status.*, done.* };
    gpa.destroy(status); gpa.destroy(done);
    return r;
}
```

`main` hands the two words to the task (C01 `FTransfer.owned`), cancels the group and takes them
back at the join that `Group.cancel` does. The task completes (`status = 1`, all three steps
done) or observes `error.Canceled` at one of its three cancelation points (`status = 2`, fewer
than three steps done). The task's `io.futexWait` is the cancelable wait of `std.Io`'s futex slots
`F` (`IoFutexImpl`, `ZigLean/Sep/Sync/IoFutex.lean`). `Proofs/Models/Cancel/Group.lean` proves over all
schedules and every `F` that these are the only results, that the task's words come back to
`main` and that every block is freed. `cancelClient_completed` and `cancelClient_canceled*` below
are kernel computations of single schedules of the hand instance (`IoFutexImpl.hand`) that reach
each of the four results; each frees every block. `completed_not_provable` is the negative: a
client proof that ignores the cancelation outcome (every result is the completed one) fails
against the contract, as the hand instance is one of its implementations.
-/

open Zig

namespace Cancel

/-- The one spawn target: `worker(io, status, done)` as a task of `group`. -/
inductive Tgt where
  | worker_task (group status done : Ptr)

variable (F : IoFutexImpl Tgt)

/-- The worker's cancelation point `i` and the steps after it; `k` steps are left. -/
def steps (status done : Ptr) : Nat → Nat → CM Tgt Unit Unit
  | _, 0 => callMC (store 4 status (1 : BitVec 32))
  | i, k + 1 => do
    match ← F.waitCancelableC ⟨⟩ status (7 : BitVec 32) with
    | .error _ => callMC (store 4 status (2 : BitVec 32))
    | .ok () => do
      callMC (store 4 done (BitVec.ofNat 32 (i + 1)))
      steps status done (i + 1) k

def worker (status done : Ptr) : ConcM Tgt Unit := (steps F status done 0 3).run' ()

def dispatch : Tgt → ConcM Tgt Unit
  | .worker_task group status done => ConcM.groupTask group (worker F status done)

/-- `main`: the result is `(status, done)`. -/
def cancelClient : ConcM Tgt (BitVec 32 × BitVec 32) :=
  (do
    let status ← callMC (alloc .heap 4 4)
    callMC (store 4 status (0 : BitVec 32))
    let done ← callMC (alloc .heap 4 4)
    callMC (store 4 done (0 : BitVec 32))
    let g ← callMC (alloc .stack 16 8)
    callMC (store 8 g IoGroup.init)
    groupAsyncC g ⟨⟩ (Tgt.worker_task g status done) (worker F status done)
    spinLoopHintC
    groupCancelC g ⟨⟩
    let s ← callMC (load (BitVec 32) 4 status)
    let d ← callMC (load (BitVec 32) 4 done)
    callMC (free status)
    callMC (free done)
    callMC (free g)
    pure (s, d) : CM Tgt Unit (BitVec 32 × BitVec 32)).run' ()

/-- The declared result contract: completed with all work done, or canceled with work left. -/
def Outcome (r : BitVec 32 × BitVec 32) : Prop :=
  (r.1 = 1 ∧ r.2 = 3) ∨ (r.1 = 2 ∧ r.2.toNat < 3)

instance (r : BitVec 32 × BitVec 32) : Decidable (Outcome r) := by
  unfold Outcome; infer_instance

/-- The value of a run and whether every block is freed, if it gave one. -/
def resultOf (r : Result ((BitVec 32 × BitVec 32) × Mem)) : Option ((BitVec 32 × BitVec 32) × Bool) :=
  match r.run with
  | some (.ok (v, m)) => some (v, m.blocks.all (!·.live))
  | _ => none

/-- The oracle that follows `xs`, then takes option 0. -/
def follow (xs : List Nat) : Nat → Nat := fun i => xs.getD i 0

/-- The hand instance (STD-05, transitional) that these single-schedule runs execute. -/
abbrev hand : IoFutexImpl Tgt := IoFutexImpl.hand

/-- The task runs all three steps before `main` cancels: completed. -/
theorem cancelClient_completed :
    resultOf (Sched.run ⟨.any, .available⟩ (dispatch hand) 60 (follow [1, 1, 1, 1, 1, 1])
      (cancelClient hand) {}) = some ((1, 3), true) := by
  decide +kernel

/-- `main` cancels before the task's first cancelation point: canceled with no step done. -/
theorem cancelClient_canceled :
    resultOf (Sched.run ⟨.any, .available⟩ (dispatch hand) 60 (follow []) (cancelClient hand) {}) =
      some ((2, 0), true) := by
  decide +kernel

/-- The request arrives while the task is at its second cancelation point: canceled with one
step done. -/
theorem cancelClient_canceled_one :
    resultOf (Sched.run ⟨.any, .available⟩ (dispatch hand) 60 (follow [1, 1, 1])
      (cancelClient hand) {}) = some ((2, 1), true) := by
  decide +kernel

/-- Canceled with two steps done. -/
theorem cancelClient_canceled_two :
    resultOf (Sched.run ⟨.any, .available⟩ (dispatch hand) 60 (follow [1, 1, 1, 1])
      (cancelClient hand) {}) = some ((2, 2), true) := by
  decide +kernel

/-- **Negative: the cancelation outcome cannot be ignored.** A client proof that assumes the
cancelable wait returns `ok` (every result is the completed `(1, 3)`) does not hold for every
implementation of the contract: the hand instance cancels the task before its first step. -/
theorem completed_not_provable :
    ¬ ∀ (F : IoFutexImpl Tgt) (o : Nat → Nat) v m,
      (Sched.run ⟨.any, .available⟩ (dispatch F) 60 o (cancelClient F) {}).run =
        some (.ok (v, m)) → v = (1, 3) := by
  intro h
  have hr := cancelClient_canceled
  unfold resultOf at hr
  split at hr
  · rename_i v m he
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    have := h hand (follow []) v m he
    rw [hr.1] at this
    exact absurd this (by decide)
  · cases hr

end Cancel
