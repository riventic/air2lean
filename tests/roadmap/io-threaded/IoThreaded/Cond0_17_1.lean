import IoThreaded.Twice
import ZigLean.Sep.Std.IoCondCancel

/-!
# std's `Io.Condition` over `Io.Threaded`'s futex: Zig 0.17.1

`ioCond`: std's translated `Io.Condition` with its cancelable `wait` is the contract's condition
(`CondCancelImpl`), over the futex slots of `Io.Threaded`'s vtable. The wait is
`waitTimeout(…, .none)`, and a canceled waiter leaves through `deregister` (`IoCondCancelCode`).
`Cond0_16_0.lean` is the text for 0.16.0, under the same names: `check.sh` compiles the version's
file as `IoThreaded.Cond`.
-/

namespace IoThreaded.Cond

open Zig Zig.Conc IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice

/-- The version's `bool` in memory. -/
abbrev eb : BoolEnc := .std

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
  σ := Io_Condition_waitUncancelableLocals
  E := Io_Condition_waitUncancelableExit
  ep := Io_Condition_waitUncancelableLocals.epoch
  setEp s v := { s with epoch := v }
  prev := Io_Condition_waitUncancelableLocals.prev_state
  setPrev s v := { s with prev_state := v }
  done := .ret
  istop := .br44
  irep := .rep45
  orep := .rep22
  iagain := Io_Condition_waitUncancelable.again45
  oagain := Io_Condition_waitUncancelable.again22
  inner := Io_Condition_waitUncancelable.loop45
  inner_eq _ _ _ := by
    simp only [Io_Condition_waitUncancelable.loop45, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  outer := Io_Condition_waitUncancelable.loop22
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitUncancelable.loop22, wait_eq, IoCondCode.outerOf, bind_assoc,
      pure_bind]
    rfl, by rfl, by rfl⟩
  R := Unit
  rv := ()
  core := Io_Condition_waitUncancelable
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitUncancelable, IoCondCode.coreOf, bind_assoc, pure_bind]; rfl,
    by rfl⟩
  wait := Io_Condition_waitUncancelable
  wait_eq := .direct fun _ _ _ => by simp only [bind_pure_unit]

/-- `Io.Timeout.toDeadline` of no timeout is no deadline. -/
theorem toDeadline_none {σ : Type} (v : Slots.Io) :
    (callC (Io_Timeout_toDeadline .none v) : CM Tgt σ Io_Timeout) = pure .none := by
  simp only [Io_Timeout_toDeadline, Io_Timeout.tag, pure_bind, StateT.run'_eq, StateT.run_bind,
    StateT.run_modify, StateT.run_get, StateT.run_pure, map_pure]
  rfl

/-- `wait` in this program: `waitTimeout(…, .none)` with `deregister`. -/
noncomputable def ioCondCancelCode :
    IoCondCancelCode Tgt (IoFutexSlots.ops slots) fun v => (cancelSlot v).wait where
  M := ioMutex
  S := Io_Condition_State
  wa := Io_Condition_State.waiters
  si := Io_Condition_State.signals
  pack := Io_Condition_State.mk
  dassert := debug_assert
  σ := Io_Condition_waitTimeoutLocals
  E := Io_Condition_waitTimeoutExit
  ep := Io_Condition_waitTimeoutLocals.epoch
  setEp s v := { s with epoch := v }
  prev := Io_Condition_waitTimeoutLocals.prev_state
  setPrev s v := { s with prev_state := v }
  done := .ret (.ok ())
  istop := .br49
  irep := .rep50
  orep := .rep24
  iagain := Io_Condition_waitTimeout.again50
  oagain := Io_Condition_waitTimeout.again24
  inner := Io_Condition_waitTimeout.loop50
  inner_eq _ _ _ := by
    simp only [Io_Condition_waitTimeout.loop50, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  σd := Io_Condition_deregisterLocals
  Ed := Io_Condition_deregisterExit
  dprev := Io_Condition_deregisterLocals.prev_state
  dsetPrev s v := { s with prev_state := v }
  dret := .ret
  drep := .rep10
  dagain := Io_Condition_deregister.again10
  dbody := Io_Condition_deregister.loop10
  dbody_eq _ _ := by
    simp only [Io_Condition_deregister.loop10, wake_eq, IoCondCancelCode.dbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  dereg := Io_Condition_deregister
  dereg_eq := ⟨_, fun _ _ => by
    simp only [Io_Condition_deregister, IoCondCancelCode.deregOf, bind_assoc, pure_bind]; rfl,
    by rfl⟩
  cdone e := .ret (.error e)
  outer p io q := Io_Condition_waitTimeout.loop24 p io q .none
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitTimeout.loop24, cancelWait_eq, IoCondCancelCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind, Io_Timeout.tag]
    rfl, by rfl, by rfl⟩
  core p io q := Io_Condition_waitTimeout p io q .none
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitTimeout, toDeadline_none, IoCondCode.coreOf, bind_assoc, pure_bind]
    rfl, by rfl, fun _ => by rfl⟩
  wait := Io_Condition_wait
  wait_eq := ⟨_, _, inferInstance, _, _, fun _ _ _ => by
    simp only [Io_Condition_wait, pure_bind]; rfl, by
      rintro _ (rfl | rfl) <;> exact ⟨_, rfl, rfl⟩⟩

/-- **std's translated `Io.Condition` over `Io.Threaded`'s futex** is a condition with a cancelable
wait (`CondCancelImpl`). -/
noncomputable def ioCond : CondCancelImpl Tgt Slots.Io :=
  ioCondCancelCode.implOf futex Futex.code.cancelWord
    (ioCondCode.implOf futex (futex.Env slots) (futex.env_persistent slots)
      (fun _ _ => futex.env_agreesAt) fun _ _ h => h)
    rfl rfl rfl slotsEnv slotsEnv_persistent (fun _ _ h => futex.env_agreesAt h.left)
    (fun _ _ h => futex.cancelEnv_wait h.right) fun _ _ h => h.left

end IoThreaded.Cond
