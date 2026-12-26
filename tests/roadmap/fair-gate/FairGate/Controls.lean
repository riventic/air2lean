import FairGate.Unroll

/-!
# What the contracts of the lock and the condition do not say, and the missing wake-up

`MutexImpl` and `CondImpl` are partial-correctness contracts: a `lock` that never returns meets
`MutexImpl` (`noLock`). So no completion theorem follows from the contracts as they are: the
`Io` gate over this mutex is an instance of the code structure that the gate's theorems are stated
for (`stuck`), and it never returns under a weakly fair oracle (`stuck_not_returns`).

The negative control of the clause: the gate that opens with `signal` instead of `broadcast`
leaves one waiter asleep. Under a weakly fair oracle it ends in a deadlock (`one_deadlocks`), so
no fairness premise can replace the wake-up (`one_not_returns`).
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched Zig.Gate Sync

/-! ## A lock that never returns meets the contract -/

/-- A function that never returns and never stops. -/
def never {Tgt : Type} : ConcM Tgt Unit := fun _ _ => .leaf none

/-- **Each mutex with a `lock` that never returns is a `MutexImpl`.** -/
def noLock {Tgt ι : Type} (M : MutexImpl Tgt ι) : MutexImpl Tgt ι :=
  { M with
    lock := fun _ _ => never
    lock_wp_resource := by
      intros
      unfold WP never
      simp only [Safe]
      exact Or.inl (Or.inr ‹_›) }

/-- `gatePair`'s code (`Sync.Gate.code`) over the mutex `noLock ioMutex`: an instance of the same
structure, by the normal forms. -/
def stuck : IoGateCode Tgt :=
  let K := Sync.Gate.code
  let waiter := IoGateCode.waiterOf (noLock ioMutex).lock K.body K.wagain K.wk K.wfin
  let gopen := IoGateCode.openOf (σ := K.σo) K.eb (noLock ioMutex).lock K.M.unlock K.C.broadcast
    K.oret K.ofin
  let k : Ptr → ThreadId → gatePairExit → CM Tgt gatePairLocals gatePairExit := fun p t₁ e =>
    match e with
    | .br19 t₂ => IoGateCode.tailOf gopen .ret p t₁ t₂
    | e => pure e
  { K with
    M := noLock ioMutex
    hM := rfl
    waiter := waiter
    waiter_eq := fun _ => rfl
    gopen := gopen
    gopen_eq := fun _ => rfl
    dispatch := fun tgt => match tgt with
      | .gateWaiter p => (fun _ => ()) <$> waiter p
      | tgt => Sync.dispatch tgt
    dispatch_eq := by intro tgt p h; cases tgt <;> cases h; rfl
    k := k
    k_br := by intros; rfl
    main := IoGateCode.mainOf K.eb K.sw K.zM K.zC gopen K.ret K.br k K.fin K.init K.bOf
    main_eq := fun _ => rfl }

theorem stuck_ends : Ends env stuck.dispatch (fun _ => 0) (stuck.main ⟨⟩) m0 2 60 := by
  intro F hF
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  run_tac kernelRefl

theorem stuck_never (k : Nat) :
    (run env stuck.dispatch (k + 60) (fun _ => 0) (stuck.main ⟨⟩) m0).run = none := by
  run_tac kernelRefl

/-- **The contracts do not give completion**: this instance never returns under a weakly fair
oracle. -/
theorem stuck_not_returns (Q : Except ErrName (BitVec 32) → Mem → Prop) :
    ¬ Total.EventuallyReturnsUnder (WeakFair env stuck.dispatch (stuck.main ⟨⟩) m0) env
      stuck.dispatch (stuck.main ⟨⟩) m0 Q := by
  refine not_returns (B := 60) stuck_ends.weakFair (fun F hF v => ?_) Q
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  rw [stuck_never]; nofun

/-! ## The missing wake-up -/

/-- `gateOpen` with the condition's `signal` in place of its `broadcast`. -/
def openOne : Ptr → ConcM Tgt Unit :=
  IoGateCode.openOf (σ := gateOpenLocals) .loose Io_Mutex_lockUncancelable Io_Mutex_unlock
    Io_Condition_signal gateOpenExit.ret Sync.Gate.code.ofin

/-- `gatePair` with it. -/
def gateOne : ConcM Tgt (Except ErrName (BitVec 32)) :=
  let K := Sync.Gate.code
  IoGateCode.mainOf K.eb K.sw K.zM K.zC openOne K.ret K.br (fun p t₁ e => match e with
    | .br19 t₂ => IoGateCode.tailOf openOne .ret p t₁ t₂
    | e => pure e) K.fin K.init K.bOf ⟨⟩

/-- `gateOne` under the schedule of `gatePair_completes`: `signal` wakes the first waiter, `main`
joins it, and then waits for the second one, which sleeps. -/
theorem one_ends (k : Nat) :
    turnState env dispatch Sync.Gate.waitersFirst gateOne m0 (k + 60) 31 = none ∧
      (run env dispatch (k + 60) Sync.Gate.waitersFirst gateOne m0).run = some (.error .deadlock) := by
  unfold gateOne openOne
  simp (config := { unfoldPartialApp := true }) only [Sync.Gate.code, dispatch, gateWaiter,
    gateWaiter.loop6, Io_Condition_waitUncancelable, Io_Condition_waitInner,
    Io_Condition_waitInner.loop23, Io_Condition_waitInner.loop56, Io_Mutex_lockUncancelable,
    Io_Mutex_lockUncancelable.loop23, Io_Mutex_unlock, Io_Condition_signal,
    Io_Condition_signal.loop11, loop_eq_unroll 2]
  constructor
  all_goals run_tac kernelRefl

/-- **Fairness does not replace the wake-up**: with one `signal` for two waiters the program does
not complete under a weakly fair oracle. -/
theorem one_not_returns (Q : Except ErrName (BitVec 32) → Mem → Prop) :
    ¬ Total.EventuallyReturnsUnder (WeakFair env dispatch gateOne m0) env dispatch gateOne m0 Q := by
  have he : Ends env dispatch Sync.Gate.waitersFirst gateOne m0 31 60 := fun F hF => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
    exact (one_ends k).1
  refine not_returns (B := 60) he.weakFair (fun F hF v => ?_) Q
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  rw [(one_ends k).2]; nofun

end Zig.FairGate
