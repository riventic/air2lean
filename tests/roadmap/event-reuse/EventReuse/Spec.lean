import EventReuse.Gen
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Std.IoEvent
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Std.IoTimeout

/-!
# std's `Io.Mutex` and `Io.Event` with `reset` and `isSet`, over every `std.Io`

`event_reuse.zig` under `--io-model translated`. The program's `Io.Mutex` is a `MutexImpl` and its
`Io.Event` an `EventImpl` (`wait`, `set`, `reset`, `isSet`) for **every `Io` whose two futex slots
meet the contract** `IoFutexImpl`. The two instances supply the generated names only. The file is
checked over the translations of 0.17.1 (`Gen.lean`) and of 0.16.0 (`check.sh`). The event's wait with a
timeout differs between the two: `Timed.lean` and `Timed016.lean`.
-/

namespace EventReuse.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

variable [Ext]

/-- The futex slots of the `Io` value `v`: `futexWaitUncancelable` at 104, `futexWake` at 112. -/
def slots (v : EventReuse.Io) : IoFutexSlots Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 104
  offWake := 112
  call f a := extCall (Ext.call1 f a.1 a.2.1 a.2.2)

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait. -/
theorem waits_eq (v : EventReuse.Io) (p : Ptr) :
    (∀ e : Io_Mutex_State, Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : Io_Event, Io_futexWaitUncancelable__anon_db8d73c2f746 v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;>
  · simp only [Io_futexWaitUncancelable__anon_66142888cd0b,
      Io_futexWaitUncancelable__anon_db8d73c2f746, slots, IoFutexSlots.ops, IoVtable.read,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
      CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
    rfl

/-- std's translated `Io.futexWake` is the slot's wake. -/
theorem wakes_eq (v : EventReuse.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_4452949d4fe3 v p c = (IoFutexSlots.ops slots).wake v p c := by
  refine ⟨?_, ?_⟩ <;>
  · by_cases h : (c == 0) = true <;>
    simp only [h, Io_futexWake__anon_abb0e28be9a9, Io_futexWake__anon_4452949d4fe3, slots,
      IoFutexSlots.ops, IoVtable.read, Bool.false_eq_true, ↓reduceIte, StateT.run'_eq,
      StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_liftM,
      bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit, extCall]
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
futex contract behind the vtable. -/
def ioMutex (F : IoFutexImpl Tgt) : MutexImpl Tgt EventReuse.Io :=
  ioMutexCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

/-- `Io.Event`'s code in this program, with `reset` and `isSet`, over the futex slots of its `Io`
values. -/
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
  reset := Io_Event_reset
  reset_eq := ⟨Io_Event_resetLocals, Io_Event_resetExit, inferInstance, .ret, _,
    fun _ => rfl, rfl⟩
  peek := Io_Event_isSet
  peek_eq := ⟨Io_Event_isSetLocals, Io_Event_isSetExit, inferInstance, .ret, _, _,
    fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **std's translated `Io.Event` is an event** (`EventImpl`) that a client may reset and use again,
over every implementation `F` of the futex contract behind the vtable. -/
def ioEvent (F : IoFutexImpl Tgt) : EventImpl Tgt EventReuse.Io :=
  ioEventCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

/-! ## The clock of a wait with a timeout -/

/-- The slot `now` (at 704) of the `Io` value `v`. -/
def clockSlot (v : EventReuse.Io) : IoClockSlot Tgt Io_Clock Io_Timestamp where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  off := 704
  call f a := extCall (Ext.call2 f a.1 a.2)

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
def TOk (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.OkLeft V

/-- What a thread needs to read the clock of `v`: its slot meets the clock contract at the clocks
`V` with the state `R`, and `R`. -/
def clock (v : EventReuse.Io) : FAssn :=
  (clockSlot v).State V (fun t => t.nanoseconds.toInt) R

end Clock

/-- **A caller's clock as the wait's state**: from the slot `now` with a function that meets the clock
contract with the state `R'`, next to the rest `K'` with the plain mode, and back. `J` is what the
caller learns again about the slot. -/
theorem clock_open {V : IoClocks Io_Clock} {R' K' : FAssn} {v : EventReuse.Io} {f : Ptr} (hv : 0 ≤ v.vtable.off)
    (hf : FnSpec (clockReadOn V.on v.userdata R')
      (clockReadIn (fun k (t : Io_Timestamp) => V k t.nanoseconds.toInt) R')
      fun a => extCall (Ext.call2 f a.1 a.2)) (hK : ∀ r, K' r → r.Plain) {r : Res}
    (h : (vtR (v.vtable.add 704) [f] ⋆ R' ⋆ K') r) :
    ∃ J K : FAssn, (∀ r, K r → r.Plain) ∧ (clock V R' v ⋆ K) r ∧
      ∀ r, (clock V R' v ⋆ K) r → (J ⋆ R' ⋆ K') r :=
  ⟨FAssn.ex fun f => (clockSlot v).Slot 704 f, K', hK,
    sep_mono_left (fun _ h => ⟨f, hf, h⟩)
      (sep_assoc' (sep_mono_left (fun _ h => sep_lift.2 ⟨hv, h⟩) h)),
    fun _ h => sep_assoc (sep_mono_left (fun _ ⟨f, _, h⟩ => sep_mono_left (fun _ h => ⟨f, h⟩) h) h)⟩

end EventReuse.Spec
