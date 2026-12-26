import FairGate.Unroll
import Proofs.Sync.Mutex
import ZigLean.Conc.Returns

/-!
# The mutex counter without its unlock, and without the wake

`Sync.MutexCounter.mutexCounter_returns`: `mutexCounter` of `examples/sync`, whose threads wait for
an `Io.Mutex`, ends under every weakly fair schedule. The two mutants here do not. Both keep the
translated client and the translated `lock`, and change `unlock` only (`counterWith`):

* `unlock` does nothing (`noUnlock`): the thread that locks twice waits for itself.
* `unlock` frees the mutex and wakes nobody (`noWake`): a thread that sleeps by then never runs again.

Each has a weakly fair schedule that ends in a deadlock, so no protocol, whatever its ghost values,
turn cost and due threads, proves it (`noUnlock_unprovable`, `noWake_unprovable`).
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched Zig.MutexCounter Sync

/-- `work` of `mutexCounter` over the translated `lock` and the given `unlock`. -/
def counterWork (unlock : Ptr → Io → ConcM Tgt Unit) : Ptr → ConcM Tgt Unit :=
  let W := Sync.MutexCounter.worker
  Counted.workOf (σ := workLocals) W.setCnt
    (Counted.bodyOf Io_Mutex_lockUncancelable unlock 16 20 W.cnt W.mid W.stop W.kB) W.again W.kW W.fin

/-- Its spawn targets. -/
def counterDispatch (unlock : Ptr → Io → ConcM Tgt Unit) : Tgt → ConcM Tgt Unit
  | .work p => (fun _ => ()) <$> counterWork unlock p
  | _ => pure ()

/-- `mutexCounter` over the translated `lock` and the given `unlock`. -/
def counterWith (unlock : Ptr → Io → ConcM Tgt Unit) : ConcM Tgt (Except ErrName (BitVec 32)) :=
  let K := Sync.MutexCounter.code
  Counted.mainOf 24 16 20 4 K.sw K.zM K.Mn.ret
    (IoMutexCounterCode.tailOf (counterWork unlock) K.Mn.ret) K.Mn.fin K.Mn.init K.Mn.cOf (⟨⟩ : Io)

/-- With the translated `unlock` it is the translated client. -/
theorem counterWith_unlock : counterWith Io_Mutex_unlock = mutexCounter ⟨⟩ := by
  have h : counterWork Io_Mutex_unlock = work := by
    funext p
    have hb : Sync.MutexCounter.worker.body = Counted.bodyOf Io_Mutex_lockUncancelable
        Io_Mutex_unlock 16 20 Sync.MutexCounter.worker.cnt _ _ Sync.MutexCounter.worker.kB :=
      funext Sync.MutexCounter.worker.body_eq
    refine Eq.trans ?_ (Sync.MutexCounter.worker.work_eq p).symm
    rw [hb]
    rfl
  rw [counterWith, h]
  exact (Sync.MutexCounter.code.Mn.main_eq ⟨⟩).symm

/-- **A program with a weakly fair schedule that ends in a deadlock has no proof**, whatever the
protocol. -/
theorem unprovable_of_deadlock {α : Type} {dispatch : Tgt → ConcM Tgt Unit} {main : ConcM Tgt α}
    {o : Nat → Nat} {j B : Nat} (he : Ends env dispatch o main m0 j B)
    (hd : ∀ k, (run env dispatch (k + B) o main m0).run = some (.error .deadlock)) {γ : Type}
    (P : Proto Tgt γ) {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr)
    (hstr : P.strict = true) {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) :
    ¬ ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n := by
  intro h
  obtain ⟨b, hb⟩ := returnsFair env (of_available rfl) dispatch G0 hcost hstr hdisp hQM
    (by decide +kernel) h o he.weakFair
  obtain ⟨r, hr, hv⟩ := hb (b + B) (Nat.le_add_right _ _)
  rw [hd] at hr
  cases hr
  rcases hv with ⟨_, _, h, -⟩ | h <;> cases h

/-! ## No unlock -/

/-- An `unlock` that does nothing. -/
def noUnlock : Ptr → Io → ConcM Tgt Unit := fun _ _ => pure ()

theorem noUnlock_ends (k : Nat) :
    turnState env (counterDispatch noUnlock) (fun _ => 0) (counterWith noUnlock) m0 (k + 60) 40 =
        none ∧
      (run env (counterDispatch noUnlock) (k + 60) (fun _ => 0) (counterWith noUnlock) m0).run =
        some (.error .deadlock) := by
  unfold counterWith counterDispatch counterWork
  simp (config := { unfoldPartialApp := true }) only [Io_Mutex_lockUncancelable,
    Io_Mutex_lockUncancelable.loop23, Counted.workOf, loop_eq_unroll 2]
  constructor
  all_goals run_tac kernelRefl

/-- **The client that never unlocks has no proof.** -/
theorem noUnlock_unprovable {γ : Type} (P : Proto Tgt γ) {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true)
    {QM : Except ErrName (BitVec 32) → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (counterDispatch noUnlock tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) :
    ¬ ∀ n, P.WP 0 (counterWith noUnlock) QM G0 { m0 with current := 0 } n :=
  unprovable_of_deadlock (fun F hF => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
    exact (noUnlock_ends k).1) (fun k => (noUnlock_ends k).2) P hcost hstr G0 hdisp hQM

/-! ## No wake -/

/-- `Io.Mutex.unlock` without its futex wake. -/
def noWake : Ptr → Io → ConcM Tgt Unit := fun p _ => do
  let _ ← StateT.run' (Zig.atomicRmwAsC .xchg .release 4 p Io_Mutex_State.unlocked :
    CM Tgt Unit Io_Mutex_State) ()
  pure ()

/-- The second and the third choice go to the other thread: it finds the mutex locked and sleeps,
and the holder then frees the mutex. -/
def sleepFirst (i : Nat) : Nat := if i = 1 ∨ i = 2 then 1 else 0

theorem noWake_ends (k : Nat) :
    turnState env (counterDispatch noWake) sleepFirst (counterWith noWake) m0 (k + 60) 40 =
        none ∧
      (run env (counterDispatch noWake) (k + 60) sleepFirst (counterWith noWake) m0).run =
        some (.error .deadlock) := by
  unfold counterWith counterDispatch counterWork
  simp (config := { unfoldPartialApp := true }) only [Io_Mutex_lockUncancelable,
    Io_Mutex_lockUncancelable.loop23, Counted.workOf, loop_eq_unroll 3]
  constructor
  all_goals run_tac kernelRefl

/-- **The client whose unlock wakes nobody has no proof.** -/
theorem noWake_unprovable {γ : Type} (P : Proto Tgt γ) {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true)
    {QM : Except ErrName (BitVec 32) → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (counterDispatch noWake tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) :
    ¬ ∀ n, P.WP 0 (counterWith noWake) QM G0 { m0 with current := 0 } n :=
  unprovable_of_deadlock (fun F hF => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
    exact (noWake_ends k).1) (fun k => (noWake_ends k).2) P hcost hstr G0 hdisp hQM

end Zig.FairGate
