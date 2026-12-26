import CondTimeout.Gen
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Std.IoEvent
import ZigLean.Sep.Std.IoCondTimed
import ZigLean.Sep.Std.IoTimeout
import ZigLean.Sep.Sync.IoSlots

/-!
# std's `Io.Condition.waitTimeout`, over every `std.Io`: Zig 0.17.1

`cond_timeout.zig` under `--io-model translated`. std's `Io.Mutex`, `Io.Event` and `Io.Condition` call
std's futex wrappers and `Io.Clock`, which call the `Io`'s vtable. Here they are a `MutexImpl`, an
`EventImpl` and a `CondTimedImpl` (`ioCond`: `waitTimeout`, with `deregister`, `signal` and
`broadcast`) for **every `Io`** whose futex slots meet the contract `IoFutexImpl`, with the wait with
a timeout next to a lock (`IoFutexImpl.TimedWord`), and whose slot `now` meets the clock contract
with `V`, the clocks it covers and a range of nanoseconds for each (`IoClocks`), and any state `R` of its
own (`IoClockSlot.State`).

For a timeout `to`, `TOk V to` says that `V` covers its clock and that std's `i96` arithmetic does not
overflow when the clock stays in `V`, and `TExpired V to` that the clock returned values of `V` at or
past the deadline.
-/

namespace CondTimeout.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn CondTimeout

variable [Ext]

/-- The futex slots of the `Io` value `v`: `futexWaitUncancelable` at 104, `futexWake` at 112. -/
def slots (v : CondTimeout.Io) : IoFutexSlots Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 104
  offWake := 112
  call f a := extCall (Ext.call1 f a.1 a.2.1 a.2.2)

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with any timeout. -/
def tslot (v : CondTimeout.Io) : IoTimedSlot Tgt Io_Timeout where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with no timeout. -/
def cslot (v : CondTimeout.Io) : IoCancelSlot Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := (tslot v).call f (a.1, a.2.1, a.2.2, .none)

/-- The slot `now` (at 704) of the `Io` value `v`. -/
def clockSlot (v : CondTimeout.Io) : IoClockSlot Tgt Io_Clock Io_Timestamp where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  off := 704
  call f a := extCall (Ext.call2 f a.1 a.2)

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait. -/
theorem waits_eq (v : CondTimeout.Io) (p : Ptr) :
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

/-- std's translated `Io.futexWaitTimeout` is the slot's wait with that timeout. -/
theorem twait_eq (v : CondTimeout.Io) (p : Ptr) (e : BitVec 32) (to : Io_Timeout) :
    Io_futexWaitTimeout__anon_e7b2900e549d v p e to = (tslot v).wait to p e := by
  simp only [Io_futexWaitTimeout__anon_e7b2900e549d, tslot, IoTimedSlot.wait, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

/-- std's translated `Io.Clock.now` is the slot's clock read. -/
theorem now_eq (v : CondTimeout.Io) (k : Io_Clock) : Io_Clock_now k v = (clockSlot v).now k := by
  simp only [Io_Clock_now, clockSlot, IoClockSlot.now, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

/-- std's translated `Io.Clock.Timestamp.now` is the slot's clock read, with its clock. -/
theorem tnow_eq (v : CondTimeout.Io) (k : Io_Clock) :
    Io_Clock_Timestamp_now v k = (do let t ← (clockSlot v).now k; pure ⟨t, k⟩) := by
  simp only [Io_Clock_Timestamp_now, clockSlot, IoClockSlot.now, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_modify, StateT.run_get,
    CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, extCall]
  rfl

/-- std's translated `Io.futexWake` is the slot's wake. -/
theorem wakes_eq (v : CondTimeout.Io) (p : Ptr) (c : BitVec 32) :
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
def ioMutex (F : IoFutexImpl Tgt) : MutexImpl Tgt CondTimeout.Io :=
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
def ioEvent (F : IoFutexImpl Tgt) : EventImpl Tgt CondTimeout.Io :=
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
def ioCondU (F : IoFutexImpl Tgt) : CondImpl Tgt CondTimeout.Io :=
  (ioCondCode F).implOf F (F.Env slots) (F.env_persistent slots) (fun _ _ => F.env_agreesAt)
    fun _ _ h => h

/-! ## The clock -/

/-- The timeout in nanoseconds; none for a value with an undefined part. -/
def dec : Io_Timeout → Option (IoTimeout Io_Clock)
  | .none => some .none
  | .duration d => some (.duration d.clock d.raw.nanoseconds.toInt)
  | .deadline t => some (.deadline t.clock t.raw.nanoseconds.toInt)
  | .undef_duration _ _ | .undef_deadline _ _ => none

section Clock

variable (V : IoClocks Io_Clock) (R : FAssn)

/-- `V` covers the timeout's clock, and std's arithmetic for a wait with the timeout does not overflow
while the clock is in `V`. -/
def TOk (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.Ok V

/-- The clock returned values of `V` at or past the timeout's deadline. -/
def TExpired (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.Expired V

/-- `dl` is what `Io.Timeout.toDeadline` returns for `to`. -/
def TDeadline (to dl : Io_Timeout) : Prop :=
  ∃ t d, dec to = some t ∧ dec dl = some d ∧ t.Ok V ∧ IoTimeout.Deadline V t d

/-- What a thread needs to read the clock of `v`: its slot meets the clock contract at the clocks
`V` with the state `R`, and `R`. -/
def clock (v : CondTimeout.Io) : FAssn :=
  (clockSlot v).State V (fun t => t.nanoseconds.toInt) R

variable {V R}

theorem now_spec (v : CondTimeout.Io) (k : Io_Clock) (hk : V.on k) :
    CTriple (clock V R v) ((clockSlot v).now k)
      (fun t => ⟪V k t.nanoseconds.toInt⟫ ⋆ clock V R v) :=
  (clockSlot v).now_spec V _ R k hk

/-- The check of `waitTimeout` after a wake-up that left no signal: is the clock at or past the
deadline? -/
def past (dl : Io_Timeout) (v : CondTimeout.Io) : ConcM Tgt Bool :=
  match dl.tag with
  | .none => pure false
  | .deadline => do
    let t ← ConcM.liftMem (StateT.lift (Io_Timeout.get_deadline dl))
    let d ← Io_Clock_Timestamp_untilNow t v
    pure (Zig.ge true d.raw.nanoseconds (0 : BitVec 96))
  | .duration => throw (.site Io_Condition_waitTimeoutLocals 106 .unreachable)

/-- `Io.Timeout.toDeadline` of no timeout is no deadline, for every clock. -/
theorem toDeadline_none (v : CondTimeout.Io) : Io_Timeout_toDeadline .none v = pure .none := by
  simp only [Io_Timeout_toDeadline, Io_Timeout.tag, pure_bind, StateT.run'_eq, StateT.run_bind,
    StateT.run_modify, StateT.run_get, StateT.run_pure, map_pure]

/-- **`Io.Timeout.toDeadline`** returns the timeout, or for a duration the clock's time plus it. -/
theorem toDeadline_spec (v : CondTimeout.Io) (to : Io_Timeout) (h : TOk V to) :
    CTriple (clock V R v) (Io_Timeout_toDeadline to v)
      (fun dl => ⟪TDeadline V to dl⟫ ⋆ clock V R v) := by
  obtain ⟨t, ht, hok⟩ := h
  cases to <;> cases ht <;>
    simp only [Io_Timeout_toDeadline, Io_Timeout.tag, Io_Clock_Timestamp_fromNow, now_eq]
  · fsym
    exact ⟨_, _, rfl, rfl, hok, rfl⟩
  · obtain ⟨hon, hr⟩ := id hok
    fsym [now_spec v _ hon]
    · obtain ⟨-, e⟩ := (hr _ ‹_›).1.add
      exact ⟨_, _, rfl, rfl, hok, _, ‹_›, by rw [← e]⟩
    all_goals exact absurd (hr _ ‹_›).1.add.1 ‹_›
  · fsym
    exact ⟨_, _, rfl, rfl, hok, rfl⟩

/-- **The check** says `true` only when the clock is at or past the deadline. -/
theorem past_spec (v : CondTimeout.Io) (to dl : Io_Timeout) (h : TDeadline V to dl) :
    CTriple (clock V R v) (past dl v) (fun b => ⟪b = true → TExpired V to⟫ ⋆ clock V R v) := by
  obtain ⟨t, d, ht, hd, hok, hD⟩ := h
  cases dl <;> cases hd <;>
    simp only [past, Io_Timeout.tag, Io_Timeout.get_deadline, Io_Clock_Timestamp_untilNow, tnow_eq,
      Io_Clock_Timestamp_durationTo, Io_Timestamp_durationTo]
  · fsym
  · cases t <;> simp [IoTimeout.Deadline] at hD
  · rename_i dl
    obtain ⟨hon, hf⟩ := hD.ok hok
    fsym [now_spec v _ hon]
    · exact fun h => ⟨t, ht, hD.expired ⟨_, ‹_›, (hf _ ‹_›).past h⟩⟩
    all_goals exact absurd (hf _ ‹_›).sub.1 ‹_›

end Clock

/-! ## The wait with a timeout -/

/-- `Io.Condition.waitTimeout(…, .none)` in this program, the cancelable wait: `deregister` and the
loops over the futex slots of its `Io` values. -/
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
    simp only [Io_Condition_waitTimeout.loop24, twait_eq, IoCondCancelCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind, Io_Timeout.tag]
    rfl, by rfl, by rfl⟩
  core p io q := Io_Condition_waitTimeout p io q .none
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitTimeout, run'_callC_bind, toDeadline_none, IoCondCode.coreOf,
      bind_assoc, pure_bind]
    rfl, by rfl, fun _ => by rfl⟩
  wait p io q := Io_Condition_waitTimeout p io q .none
  wait_eq := ⟨Unit, _, inferInstance, pure, pure,
    fun _ _ _ => by simp only [bind_pure, run'_callC], fun r _ => ⟨r, rfl, rfl⟩⟩

/-- What the vtable of `v` must hold for the cancelable wait: the three futex slots' functions, the
one of `futexWait` with no timeout. -/
def cancelEnv (F : IoFutexImpl Tgt) (v : CondTimeout.Io) : FAssn :=
  F.Env slots v ⋆ F.CancelEnv cslot v

/-- The condition with its cancelable wait, over the slots (`CondCancelImpl`). -/
def ioCondCancel (F : IoFutexImpl Tgt) (hFc : F.CancelWord) : CondCancelImpl Tgt CondTimeout.Io :=
  (ioCondCancelCode F).implOf F hFc (ioCondU F) rfl rfl rfl (cancelEnv F)
    (fun v => (F.env_persistent slots v).sep (F.cancelEnv_persistent cslot v))
    (fun _ _ h => F.env_agreesAt h.left) (fun _ _ h => F.cancelEnv_wait h.right)
    fun _ _ h => h.left

-- so that a wait without one of these calls fails at the call's name (mutations.py)
seal Io_Condition_deregister Io_Mutex_lockUncancelable in
/-- `Io.Condition.waitTimeout`'s code in this program, over the futex slots of its `Io` values. -/
def ioCondTimedCode (F : IoFutexImpl Tgt) :
    IoCondTimedCode Tgt (IoFutexSlots.ops slots) fun to v => (tslot v).wait to where
  toIoCondDeregCode := (ioCondCancelCode F).toIoCondDeregCode
  toDl := Io_Timeout_toDeadline
  past := past
  outer dl p io q := Io_Condition_waitTimeout.loop24 p io q dl
  outer_eq := ⟨_, fun _ _ _ _ => by
    simp only [Io_Condition_waitTimeout.loop24, twait_eq, IoCondCancelCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind]
    rfl, fun dl _ _ _ => by
      have h : (ioCondCancelCode F).istop = .br49 := rfl
      cases dl <;>
        simp only [h, Io_Timeout.tag, past, Io_Timeout.get_deadline, callC_bind, callC_pure,
          bind_assoc, Norm.ite_bind, pure_bind] <;> rfl, fun _ _ _ _ => by rfl⟩
  waitTimeout p io q to := Io_Condition_waitTimeout p io q to
  wait_eq := ⟨_, fun _ _ _ _ => by
    simp only [Io_Condition_waitTimeout, run'_callC_bind, IoCondCode.coreOf, bind_assoc, pure_bind]
    rfl, by rfl, fun _ => by rfl⟩

section Impl

/-- The futex wait's condition `OkW` on its timeout holds at every deadline that the condition's wait
gives it. The futex wait may compute `deadline - now`, the condition's own check is `now - deadline`. -/
abbrev WaitOk (V : IoClocks Io_Clock) (OkW : Io_Timeout → Prop) : Prop :=
  ∀ to dl, TOk V to → TDeadline V to dl → OkW dl

variable (F : IoFutexImpl Tgt) (hFc : F.CancelWord) {OkW : Io_Timeout → Prop}
  {V : IoClocks Io_Clock} {R : FAssn}
  (hFt : ∀ v, F.TimedWord Io_Timeout (fun to => to ≠ .none) OkW (clock V R v))
  (hokW : WaitOk V OkW)

/-- What the vtable of `v` must hold for the wait with a timeout: the three futex slots' functions. -/
def timedEnv (v : CondTimeout.Io) : FAssn := F.Env slots v ⋆ IoFutexImpl.TimedEnv (hFt v) tslot v

/-- **std's translated `Io.Condition` is a condition with a wait with a timeout** (`CondTimedImpl`),
over every implementation `F` of the futex contract behind the vtable that has a wait with a timeout at
a word next to a lock, and every clock (`clock`). Its cancelable wait is `waitTimeout` at `.none`. -/
def ioCond : CondTimedImpl Tgt CondTimeout.Io (TOk V) (TExpired V) :=
  (ioCondTimedCode F).implOf (TDeadline V) F (clock V R) hFt (ioCondCancel F hFc) rfl rfl rfl
    (timedEnv F hFt)
    (fun v => (F.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent (hFt v) tslot v))
    (fun _ _ h => F.env_agreesAt h.left)
    (fun _ _ h to p e n => IoFutexImpl.timedEnv_wait h.right to p e n)
    (fun _ _ h => h.left) hokW (fun v to h => toDeadline_spec v to h)
    (fun v to dl h => past_spec v to dl h) fun to dl h he hn => by
      obtain ⟨t, d, ht, hd, -, hD⟩ := h
      obtain ⟨t', ht', he⟩ := he
      cases ht.symm.trans ht'
      subst hn; cases hd
      exact hD.ne_none he rfl

end Impl

end CondTimeout.Spec
