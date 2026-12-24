import CondCancel.Receive
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Std.IoEvent
import ZigLean.Sep.Std.IoCondCancel
import ZigLean.Sep.Sync.IoSlots

/-!
# std's `Io.Condition` with its cancelable wait, over every `std.Io`: Zig 0.17.1

`receive.zig` under `--io-model translated`. std's `Io.Mutex`, `Io.Event` and `Io.Condition` call
std's futex wrappers, which call the `Io`'s vtable. Here they are a `MutexImpl`, an `EventImpl` and
a `CondCancelImpl` (`ioCond`: `wait`, with `deregister`, and `signal`) for **every `Io` whose three
futex slots meet the contract** `IoFutexImpl`, with its cancelable wait next to a lock
(`IoFutexImpl.CancelWord`).
-/

namespace CondCancel.ReceiveSpec

open Zig Zig.Conc Zig.Conc.Proto CondCancel.Receive

variable [Ext]

/-- The futex slots of the `Io` value `v`: `futexWaitUncancelable` at 104, `futexWake` at 112. -/
def slots (v : Receive.Io) : IoFutexSlots Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 104
  offWake := 112
  call f a := extCall (Ext.call1 f a.1 a.2.1 a.2.2)

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with no timeout. -/
def cslot (v : Receive.Io) : IoCancelSlot Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2 .none)

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait. -/
theorem waits_eq (v : Receive.Io) (p : Ptr) :
    (∀ e : Io_Mutex_State, Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : Io_Event, Io_futexWaitUncancelable__anon_db8d73c2f746 v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : BitVec 32, Io_futexWaitUncancelable__anon_71adb1d04dcd v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · simp only [Io_futexWaitUncancelable__anon_66142888cd0b,
      Io_futexWaitUncancelable__anon_db8d73c2f746, Io_futexWaitUncancelable__anon_71adb1d04dcd,
      slots, IoFutexSlots.ops, IoVtable.read, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM, bind_assoc, pure_bind, map_bind,
      map_pure, bind_pure_unit, extCall]
    rfl

/-- std's translated `Io.futexWaitTimeout` with no timeout is the slot's cancelable wait. -/
theorem cwait_eq (v : Receive.Io) (p : Ptr) (e : BitVec 32) :
    Io_futexWaitTimeout__anon_e7b2900e549d v p e .none = (cslot v).wait p e := by
  simp only [Io_futexWaitTimeout__anon_e7b2900e549d, cslot, IoCancelSlot.wait, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

/-- std's translated `Io.futexWake` is the slot's wake. -/
theorem wakes_eq (v : Receive.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_4452949d4fe3 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_61005c422fa7 v p c = (IoFutexSlots.ops slots).wake v p c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · by_cases h : (c == 0) = true <;>
    simp only [h, Io_futexWake__anon_abb0e28be9a9, Io_futexWake__anon_4452949d4fe3,
      Io_futexWake__anon_61005c422fa7, slots, IoFutexSlots.ops, IoVtable.read,
      Bool.false_eq_true, ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure,
      bind_pure_unit, extCall]
    rfl

/-- The states of `Io.Mutex`. -/
def ioMutexS : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program, over the futex slots of its `Io` values. -/
def ioMutexCode : IoMutexCode Tgt (IoFutexSlots.ops slots) where
  S := Io_Mutex_State
  st := ioMutexS
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, waits_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, waits_eq, IoMutexCode.lockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, wakes_eq, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **std's translated `Io.Mutex` is a mutex** (`MutexImpl`), over every implementation `F` of the
futex contract behind the vtable. Its environment for the `Io` value `v` is `F.Env slots v`: the
two futex slots of `v`'s vtable hold functions that meet `F`. -/
def ioMutex (F : IoFutexImpl Tgt) : MutexImpl Tgt Receive.Io :=
  ioMutexCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

/-- `Io.Event`'s code in this program, over the futex slots of its `Io` values. -/
def ioEventCode : IoEventCode Tgt (IoFutexSlots.ops slots) where
  ε := Io_Event
  unset := .unset
  waiting := .waiting
  isSet := .is_set
  μ := Io_Event_setLocals
  ν := Io_Event_setExit
  smid := .br3
  sret := .ret
  kX p io
    | .waiting => do
      Zig.callC ((IoFutexSlots.ops slots).wake io p (4294967295 : BitVec 32))
      pure .br3
    | .unset | .is_set => pure .br3
  kS
    | .br3 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  set := Io_Event_set
  set_eq _ _ := by simp only [Io_Event_set, wakes_eq, IoEventCode.setOf, pure_bind]; rfl
  σ := Io_Event_waitUncancelableLocals
  E := Io_Event_waitUncancelableExit
  ret := .ret
  mid := .br2
  rep := .rep17
  again := Io_Event_waitUncancelable.again17
  kB v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br18
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br18 => pure .rep17
    | e => pure e
  body := Io_Event_waitUncancelable.loop17
  body_eq _ _ := by
    simp only [Io_Event_waitUncancelable.loop17, waits_eq, IoEventCode.bodyOf, bind_assoc,
      pure_bind]
    rfl
  kP v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br7
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br7 => pure .br2
    | e => pure e
  kL p io
    | .br2 => Zig.loop (Io_Event_waitUncancelable.loop17 p io) Io_Event_waitUncancelable.again17
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  wait := Io_Event_waitUncancelable
  wait_eq _ _ := by
    simp only [Io_Event_waitUncancelable, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl

/-- **std's translated `Io.Event` is an event** (`EventImpl`), over every implementation `F` of the
futex contract behind the vtable. -/
def ioEvent (F : IoFutexImpl Tgt) : EventImpl Tgt Receive.Io :=
  ioEventCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

/-- `Io.Condition`'s code in this program, over the futex slots of its `Io` values. -/
def ioCondCode (F : IoFutexImpl Tgt) : IoCondCode Tgt (IoFutexSlots.ops slots) where
  M := ioMutex F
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
    simp only [Io_Condition_signal.loop11, wakes_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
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
    simp only [Io_Condition_broadcast.loop11, wakes_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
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
    simp only [Io_Condition_waitUncancelable.loop22, waits_eq, IoCondCode.outerOf, bind_assoc,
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

/-- **std's translated `Io.Condition` is a condition** (`CondImpl`), over every implementation `F`
of the futex contract behind the vtable. -/
def ioCondU (F : IoFutexImpl Tgt) : CondImpl Tgt Receive.Io :=
  (ioCondCode F).implOf F (F.Env slots) (F.env_persistent slots) (fun _ _ => F.env_agreesAt)
    fun _ _ h => h

/-! ## The cancelable wait -/

/-- `Io.Timeout.toDeadline` of no timeout is no deadline. -/
theorem toDeadline_none {σ : Type} (v : Receive.Io) :
    (callC (Io_Timeout_toDeadline .none v) : CM Tgt σ Io_Timeout) = pure .none := by
  simp only [Io_Timeout_toDeadline, Io_Timeout.tag, pure_bind, StateT.run'_eq, StateT.run_bind,
    StateT.run_modify, StateT.run_get, StateT.run_pure, map_pure]
  rfl

/-- `Io.Condition.wait`'s code in this program: `waitTimeout(…, .none)` with `deregister`, over
the futex slots of its `Io` values. -/
def ioCondCancelCode (F : IoFutexImpl Tgt) :
    IoCondCancelCode Tgt (IoFutexSlots.ops slots) fun v => (cslot v).wait where
  M := ioMutex F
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
    simp only [Io_Condition_deregister.loop10, wakes_eq, IoCondCancelCode.dbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  dereg := Io_Condition_deregister
  dereg_eq := ⟨_, fun _ _ => by
    simp only [Io_Condition_deregister, IoCondCancelCode.deregOf, bind_assoc, pure_bind]; rfl,
    by rfl⟩
  cdone e := .ret (.error e)
  outer p io q := Io_Condition_waitTimeout.loop24 p io q .none
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitTimeout.loop24, cwait_eq, IoCondCancelCode.outerOf, bind_assoc,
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

/-- What the vtable of `v` must hold for the cancelable wait: the three futex slots' functions. -/
def cancelEnv (F : IoFutexImpl Tgt) (v : Receive.Io) : FAssn :=
  F.Env slots v ⋆ F.CancelEnv cslot v

/-- **std's translated `Io.Condition` is a condition with a cancelable wait** (`CondCancelImpl`),
over every implementation `F` of the futex contract behind the vtable that has a cancelable wait at
a word next to a lock. -/
def ioCond (F : IoFutexImpl Tgt) (hFc : F.CancelWord) : CondCancelImpl Tgt Receive.Io :=
  (ioCondCancelCode F).implOf F hFc (ioCondU F) rfl rfl rfl (cancelEnv F)
    (fun v => (F.env_persistent slots v).sep (F.cancelEnv_persistent cslot v))
    (fun _ _ h => F.env_agreesAt h.left) (fun _ _ h => F.cancelEnv_wait h.right)
    fun _ _ h => h.left

end CondCancel.ReceiveSpec
