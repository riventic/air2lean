import CondCancel.ReceiveClient
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Conc.RunResult

/-!
# Runs of std's cancelable condition wait of Zig 0.17.1 through a vtable

The programs run over `io`, whose vtable is global 0 and whose three futex functions are the hand
model's (`handExt`).

* `hand_env`: the start memory has the environment that `ReceiveClient`'s results ask for, so their
  premise is satisfiable; `hand_safe` is the result for this memory.
* `runCancel` cancels a waiter: two receivers, of which the first waits cancelably and passes its
  wake-up on when it was not canceled, a cancelation of that waiter, a signal without a value, and
  the producer. When both receivers wait, one of the signals may be the canceled waiter's.
  `epoch_run`, `clamp_run` and `consume_run` are three schedules in which std's code completes.
  `mutations.py` changes one step of `deregister`, and one of these runs then deadlocks.
* `timeout_no_env`: an `Io` whose `futexWait` returns `error.Timeout` for no timeout has no such
  environment, for any implementation of the contract that is ready for the wait (`ReadyMain`):
  `handoff` over it panics (`timeout_panics`), because `Io.Condition.wait` has `unreachable` there.
  By the same schedule `handoff` over the hand model ends with 7 (`handoff_completes`).
-/

namespace CondCancel.ReceiveRuns

open Zig Zig.Conc CondCancel.Receive CondCancel.ReceiveSpec CondCancel.ReceiveClient

/-- The vtable's functions: `futexWait`, `futexWaitUncancelable`, `futexWake`. -/
def fc : Ptr := ⟨some 1000, 0⟩
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

/-- The environment whose function at `fc` is `wait` when called with no timeout. -/
@[reducible] def extOf (wait : Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) : Ext where
  call0 f _ p x t := match t with
    | .none => if f == fc then wait p x else throw .illegal
    | _ => throw .illegal
  call1 := handCall
  call2 _ _ _ := throw .illegal

/-- The hand model's three functions. -/
@[reducible] def handExt : Ext := extOf (IoFutexImpl.hand.waitCancelable ⟨⟩)

/-- The `Io` whose vtable is global 0. -/
def io : Receive.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes from its start to its futex slots, the only ones that the programs read. -/
def vtBytes : Array Byte :=
  Array.replicate 96 Byte.undef ++ Enc.encode fc ++ Enc.encode fw ++ Enc.encode fk

/-- The vtable, and a `Box` of `runCancel` at its start values, which are zeros. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(vtBytes, 8, .constGlobal), (Array.replicate 24 (.int 0), 4, .global)]

/-! ## The environment -/

theorem hand_env (σ : Placement) : letI := handExt
    (Mem.ofGlobals σ gs).Knows (cancelEnv (IoFutexImpl.hand : IoFutexImpl Tgt) io) := by
  letI := handExt
  have hF : IoFutexImpl.hand.Slots (slots io) fw fk :=
    { wait := fun _ _ _ _ _ => rfl, wake := fun _ _ _ _ _ => rfl }
  have hFc : IoFutexImpl.hand.CancelSlot (cslot io) fc := { wait := fun _ _ _ _ _ => rfl }
  have hc : vtBytes.extract 96 104 = Enc.encode fc := by decide +kernel
  have hw : vtBytes.extract 104 112 = Enc.encode fw := by decide +kernel
  have hk : vtBytes.extract 112 120 = Enc.encode fk := by decide +kernel
  exact .sep (IoFutexImpl.env_persistent _ slots io)
    (hF.env .emp (IoFutexSlots.known_of_global (S := slots io) (j := 0) (v := 0) rfl (by decide)
      (by decide) rfl (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
      (by decide +kernel) (by decide +kernel)
      ((congrArg Enc.decode hw).trans (LawfulEnc.decode_encode _))
      ((congrArg Enc.decode hk).trans (LawfulEnc.decode_encode _))))
    (hFc.env .emp (IoVtable.slot_of_global (S := (cslot io).toIoVtable) (j := 0) (v := 0) rfl
      (by decide) (by decide) rfl (show (0 + 96) % 8 = 0 by decide) (by decide +kernel)
      ((congrArg Enc.decode hc).trans (LawfulEnc.decode_encode _))))

/-- **No run of `handoff` over the hand model gives an error**, with `signal` or `broadcast`. -/
theorem hand_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} (all : Bool) {e : Error} (he : e ≠ .stackOverflow) : letI := handExt
    (Sched.run env dispatch fuel o (handoff io all) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI := handExt
  handoff_safe IoFutexImpl.hand_cancelWord env henv (by decide +kernel) (hand_env σ)
    (fun _ _ _ _ _ _ _ => trivial) all he

/-! ## The runs -/

/-- `runCancel`'s `Box`, global 1. -/
def box (off : Int := 0) : Ptr := ⟨some 1, off⟩

section
variable [Ext]

/-- The two receivers: with `true` the cancelable one. -/
def receiver : Tgt → ConcM Tgt Unit
  | .producer (p, v, true) => do
    match ← receive p v with
    | .ok _ => Io_Condition_signal (p.add 4) v
    | .error _ => pure ()
  | .producer (p, v, false) => discard (receiveUncancelable p v)

/-- `runCancel`'s main thread. -/
def mainCancel : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, true))) with
  | .error e => pure (.error e)
  | .ok a =>
    ConcM.liftMem (Thread.requestCancel #[a])
    Io_Condition_signal (box 4) io
    match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
    | .error e => pure (.error e)
    | .ok b =>
      producer box io false
      let _ ← ConcM.sync (Tgt := Tgt) (.join a)
      let _ ← ConcM.sync (Tgt := Tgt) (.join b)
      pure (.ok 0)

/-- The run whose schedule's first choices are `l` (then option 0). -/
def runCancel (l : List Nat) :=
  Sched.run ⟨.any, .available⟩ receiver 1000 (fun n => l.getD n 0) mainCancel
    (Mem.ofGlobals .fresh gs)

/-- `handoff` by such a schedule. -/
def runHandoff (l : List Nat) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) (handoff io false)
    (Mem.ofGlobals .fresh gs)

end

attribute [local zig_run] handCall receiver mainCancel runCancel runHandoff

/-- The canceled waiter owes a wake, and the other receiver is on its way to sleep. -/
theorem epoch_run : letI := handExt
    Witness.okVal (runCancel [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 2, 0, 0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 1]) = some 0 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- The canceled waiter was the only one, with the signal for it: `(1, 1)` becomes `(0, 0)`. -/
theorem clamp_run : letI := handExt
    Witness.okVal (runCancel [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 1]) = some 0 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- Two waiters and one signal: `(2, 1)` becomes `(1, 1)`, the signal for the other receiver. -/
theorem consume_run : letI := handExt
    Witness.okVal (runCancel [0, 1, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 1, 0, 1, 0, 2, 2, 0, 0, 0, 2, 0, 0, 1, 2, 0, 2]) = some 0 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-! ## A futex wait outside the contract -/

/-- `futexWait` returns `error.Timeout` for no timeout. -/
@[reducible] def timeoutExt : Ext := extOf fun _ _ => pure (.error "Timeout")

/-- `main` waits, and the producer wakes it. -/
theorem handoff_completes : letI := handExt; Witness.okVal (runHandoff []) = some 7 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem timeout_panics : letI := timeoutExt
    Witness.errOf (runHandoff []) = some .panic := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **No implementation of the contract that is ready for the wait has such a wait.** -/
theorem timeout_no_env (F : IoFutexImpl Tgt) (hFc : F.CancelWord) : letI := timeoutExt
    ReadyMain F io gs.length → ¬ (Mem.ofGlobals .fresh gs).Knows (cancelEnv F io) := fun hrdy hE =>
  letI := timeoutExt
  handoff_safe hFc ⟨.any, .available⟩ rfl (by decide +kernel) hE hrdy false (by decide)
    (Witness.errOf_eq_some.mp timeout_panics)

end CondCancel.ReceiveRuns
