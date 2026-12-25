import IoThreaded.Twice
import ZigLean.Sep.Std.IoCondCancel

/-!
# std's `Io.Condition` over `Io.Threaded`'s futex: Zig 0.16.0

`ioCond`: std's translated `Io.Condition` with its cancelable `wait` is the contract's condition
(`CondCancelImpl`), over the futex slots of `Io.Threaded`'s vtable. Both waits are `waitInner`, whose
last argument is `uncancelable`. A canceled waiter of this version leaves with no wake for the others,
which is not the contract's step; `Io.Threaded`'s futex has no pending request at a thread that is
ready (`IoFutexImpl.Pending`), so this waiter is never canceled (`IoCondLateCancelCode`).
`Cond0_17_1.lean` is the text for 0.17.1, under the same names: `check.sh` compiles the version's
file as `IoThreaded.Cond`.
-/

namespace IoThreaded.Cond

open Zig Zig.Conc IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice

/-- The version's `bool` in memory. -/
abbrev eb : BoolEnc := .loose

variable [Os.HasEnv]

/-- `signal`, `broadcast` and `waitUncancelable` in this program, over the futex slots of its `Io`
values. -/
noncomputable def ioCondCode : IoCondCode Tgt (IoFutexSlots.ops slots) where
  M := ioMutex
  S := Io_Condition_State
  wa := Io_Condition_State.waiters
  si := Io_Condition_State.signals
  pack := Io_Condition_State.mk
  dassert := debug_assert
  σs := Io_Condition_signalLocals
  Es := Io_Condition_signalExit
  sprev := Io_Condition_signalLocals.prev_state
  ssetPrev s v := { s with prev_state := v }
  sret := .ret
  sstop := .br10
  srep := .rep11
  sagain := Io_Condition_signal.again11
  sbody := Io_Condition_signal.loop11
  sbody_eq _ _ := by
    simp only [Io_Condition_signal.loop11, wake_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  signal := Io_Condition_signal
  signal_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Condition_signal, IoCondCode.signalOf, bind_assoc, pure_bind]; rfl,
    by rfl, by rfl, by rfl⟩
  σb := Io_Condition_broadcastLocals
  Eb := Io_Condition_broadcastExit
  bprev := Io_Condition_broadcastLocals.prev_state
  bsetPrev s v := { s with prev_state := v }
  bret := .ret
  bstop := .br10
  brep := .rep11
  bagain := Io_Condition_broadcast.again11
  bbody := Io_Condition_broadcast.loop11
  bbody_eq _ _ := by
    simp only [Io_Condition_broadcast.loop11, wake_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  broadcast := Io_Condition_broadcast
  broadcast_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Condition_broadcast, IoCondCode.signalOf, bind_assoc, pure_bind]; rfl,
    by rfl, by rfl, by rfl⟩
  σ := Io_Condition_waitInnerLocals
  E := Io_Condition_waitInnerExit
  ep := Io_Condition_waitInnerLocals.epoch
  setEp s v := { s with epoch := v }
  prev := Io_Condition_waitInnerLocals.prev_state
  setPrev s v := { s with prev_state := v }
  done := .ret (.ok ())
  istop := .br55
  irep := .rep56
  orep := .rep23
  iagain := Io_Condition_waitInner.again56
  oagain := Io_Condition_waitInner.again23
  inner := Io_Condition_waitInner.loop56
  inner_eq _ _ _ := by
    simp only [Io_Condition_waitInner.loop56, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  outer p io q := Io_Condition_waitInner.loop23 p io q true
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitInner.loop23, wait_eq, IoCondCode.outerOf, bind_assoc, pure_bind,
      Norm.ite_bind, ↓reduceIte, isNonErr, isErr, Bool.not_false]; rfl,
    by simp only [pure_bind], by simp only [pure_bind]⟩
  R := Except ErrName Unit
  rv := .ok ()
  core p io q := Io_Condition_waitInner p io q true
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitInner, IoCondCode.coreOf, bind_assoc, pure_bind]; rfl, by rfl⟩
  wait := Io_Condition_waitUncancelable
  wait_eq := .call (σ := Io_Condition_waitUncancelableLocals) _
    Io_Condition_waitUncancelableExit.ret _ (fun _ _ _ => by
      simp only [Io_Condition_waitUncancelable, pure_bind]; rfl)
      (by simp only [isNonErr, isErr, Bool.not_false, ↓reduceIte, pure_bind]) (by rfl)

/-- std's translated `Io.futexWait` at a condition's epoch is the slot's cancelable wait. -/
theorem epochWait_eq (v : Slots.Io) (p : Ptr) (e : BitVec 32) :
    Io_futexWait__anon_3817be9445db v p e = (cancelSlot v).wait p e := by
  simp only [Io_futexWait__anon_3817be9445db, cancelWait_eq, StateT.run'_eq, StateT.run_bind,
    StateT.run_pure, CNorm.run_callC, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]

/-- `wait` in this program: `waitInner(…, false)`. -/
noncomputable def ioCondCancelCode : IoCondLateCancelCode Tgt fun v => (cancelSlot v).wait where
  toIoCondBase := ioCondCode.toIoCondBase
  toIoCondLoop := ioCondCode.toIoCondLoop
  outer p io q := Io_Condition_waitInner.loop23 p io q false
  outer_eq _ _ _ := ⟨_, by
    simp only [Io_Condition_waitInner.loop23, epochWait_eq, IoCondCancelCode.lateOf,
      IoCondCancelCode.pollOf, bind_assoc, pure_bind, Norm.ite_bind, Bool.false_eq_true, ↓reduceIte]
    rfl, by rfl, by rfl⟩
  core p io q := Io_Condition_waitInner p io q false
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitInner, IoCondCode.coreOf, bind_assoc, pure_bind]; rfl, by rfl⟩
  wait := Io_Condition_wait
  wait_eq := ⟨Io_Condition_waitLocals, Io_Condition_waitExit, inferInstance, _, _, fun _ _ _ => by
    simp only [Io_Condition_wait, pure_bind]; rfl, _, rfl, rfl⟩

/-- **std's translated `Io.Condition` over `Io.Threaded`'s futex** is a condition with a cancelable
wait (`CondCancelImpl`). -/
noncomputable def ioCond : CondCancelImpl Tgt Slots.Io :=
  ioCondCancelCode.implOf futex Futex.code.cancelWord (fun _ _ h => h)
    (ioCondCode.implOf futex (futex.Env slots) (futex.env_persistent slots)
      (fun _ _ => futex.env_agreesAt) fun _ _ h => h)
    rfl rfl rfl slotsEnv slotsEnv_persistent (fun _ _ h => futex.cancelEnv_wait h.right)
    fun _ _ h => h.left

end IoThreaded.Cond
