import EventReuse.Spec
import ZigLean.Sep.Std.IoCondTimed
import ZigLean.Sep.Std.IoEventTimed
import ZigLean.Sep.Std.IoTimeout

/-!
# std's `Io.Event.waitTimeout`, over every `std.Io` and every clock: Zig 0.17.1

The program's `Io.Event` with its wait with a timeout is an `EventTimedImpl` for **every `Io`** whose
futex slots meet the contract `IoFutexImpl`, with the wait with every timeout next to a lock
(`IoFutexImpl.TimedWord`), and whose slot `now` meets the clock contract with `V`, the clocks it
covers and a range of nanoseconds for each (`IoClocks`), and any state `R` of its own (`IoClockSlot.State`).

For a timeout `to`, `TOk V to` says that `V` covers its clock and that std's `i96` arithmetic does not
overflow when the clock stays in `V`, `TEnds to` that there is a timeout at all, and `TExpired V to` that the clock returned values of
`V` at or past the deadline. `Timed016.lean` has the same names for 0.16.0.
-/

namespace EventReuse.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

variable [Ext]

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with any timeout. -/
def tslot (v : EventReuse.Io) : IoTimedSlot Tgt Io_Timeout where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- The slot `now` (at 704) of the `Io` value `v`. -/
def clockSlot (v : EventReuse.Io) : IoClockSlot Tgt Io_Clock Io_Timestamp where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  off := 704
  call f a := extCall (Ext.call2 f a.1 a.2)

/-- std's translated `Io.futexWaitTimeout` is the slot's wait with that timeout. -/
theorem twait_eq (v : EventReuse.Io) (p : Ptr) (e : Io_Event) (to : Io_Timeout) :
    Io_futexWaitTimeout__anon_789ef504e0d5 v p e to =
      (tslot v).wait to p (IoFutexImpl.bits32 e) := by
  simp only [Io_futexWaitTimeout__anon_789ef504e0d5, tslot, IoTimedSlot.wait, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

/-- std's translated `Io.Clock.now` is the slot's clock read. -/
theorem now_eq (v : EventReuse.Io) (k : Io_Clock) : Io_Clock_now k v = (clockSlot v).now k := by
  simp only [Io_Clock_now, clockSlot, IoClockSlot.now, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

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
def TOk (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.OkLeft V

/-- The timeout can end the wait. -/
def TEnds (to : Io_Timeout) : Prop := to ≠ .none

/-- The clock returned values of `V` at or past the timeout's deadline. -/
def TExpired (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.Expired V

/-- `dl` is what `Io.Timeout.toDeadline` returns for `to`. -/
def TDeadline (to dl : Io_Timeout) : Prop :=
  ∃ t d, dec to = some t ∧ dec dl = some d ∧ t.OkLeft V ∧ IoTimeout.Deadline V t d

/-- What a thread needs to read the clock of `v`: its slot meets the clock contract at the clocks
`V` with the state `R`, and `R`. -/
def clock (v : EventReuse.Io) : FAssn :=
  (clockSlot v).State V (fun t => t.nanoseconds.toInt) R

variable {V R}

theorem now_spec (v : EventReuse.Io) (k : Io_Clock) (hk : V.on k) :
    CTriple (clock V R v) ((clockSlot v).now k)
      (fun t => ⟪V k t.nanoseconds.toInt⟫ ⋆ clock V R v) :=
  (clockSlot v).now_spec V _ R k hk

/-- **A caller's clock as the wait's state**: from the slot `now` with a function that meets the clock
contract with the state `R'`, next to the rest `K'` with the plain mode, and back. `J` is what the
caller learns again about the slot. -/
theorem clock_open {R' K' : FAssn} {v : EventReuse.Io} {f : Ptr} (hv : 0 ≤ v.vtable.off)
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

/-- The decision of `waitTimeout` after a wake-up that found the event not set: is no time left until
the deadline? -/
def past (dl : Io_Timeout) (v : EventReuse.Io) : ConcM Tgt Bool := do
  let r ← Io_Timeout_toDurationFromNow dl v
  pure (r.elim false fun d => Zig.le true d.raw.nanoseconds (0 : BitVec 96))

/-- **`Io.Timeout.toDeadline`** returns the timeout, or for a duration the clock's time plus it. -/
theorem toDeadline_spec (v : EventReuse.Io) (to : Io_Timeout) (h : TOk V to) :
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

/-- **The decision** says `true` only when the clock is at or past the deadline. -/
theorem past_spec (v : EventReuse.Io) (to dl : Io_Timeout) (h : TDeadline V to dl) :
    CTriple (clock V R v) (past dl v) (fun b => ⟪b = true → TExpired V to⟫ ⋆ clock V R v) := by
  obtain ⟨t, d, ht, hd, hok, hD⟩ := h
  cases dl <;> cases hd <;>
    simp only [past, Io_Timeout_toDurationFromNow, Io_Timeout.tag, Io_Timeout.get_deadline,
      Io_Clock_Timestamp_durationFromNow, now_eq, Io_Timestamp_durationTo]
  · fsym
  · cases t <;> simp [IoTimeout.Deadline] at hD
  · obtain ⟨hon, hf⟩ := hD.okLeft hok
    fsym [now_spec v _ hon]
    · exact fun h => ⟨t, ht, hD.expired ⟨_, ‹_›, (hf _ ‹_›).due h⟩⟩
    all_goals exact absurd (hf _ ‹_›).sub.1 ‹_›

end Clock

/-! ## The wait with a timeout -/

/-- `Io.Event.waitTimeout`'s code in this program, over the futex slots of its `Io` values. -/
def ioEventTimedCode : IoEventTimedCode Tgt (IoFutexSlots.ops slots) fun to v => (tslot v).wait to
    where
  toIoEventCode := ioEventCode
  τ := Io_Event_waitTimeoutLocals
  X := Io_Event_waitTimeoutExit
  xret := .ret
  xmid := .br3
  xrep := .rep19
  past := past
  kT dl v
    | .unset => throw (.site Io_Event_waitTimeoutLocals 34 .unreachable)
    | .waiting => do
      let b ← callC (past dl v)
      pure (if b = true then .ret (.error "Timeout") else .rep19)
    | .is_set => pure (.ret (.ok ()))
  rest to p v := do
    let dl ← callC (Io_Timeout_toDeadline to v)
    Zig.loop (Io_Event_waitTimeout.loop19 p v to dl) Io_Event_waitTimeout.again19
  waitTimeout := Io_Event_waitTimeout
  timed_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Io_Event_waitTimeout, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl, by rfl, by rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

/-- The generated loop's body is a tick and a pass. -/
theorem loop_eq (p : Ptr) (v : EventReuse.Io) (to dl : Io_Timeout) :
    Io_Event_waitTimeout.loop19 p v to dl = (do
      callMC tick
      ioEventTimedCode.pass to dl p v) := by
  simp only [Io_Event_waitTimeout.loop19, twait_eq, IoEventTimedCode.pass, bind_assoc, pure_bind]
  refine congrArg (callMC tick >>= ·) (funext fun _ => ?_)
  refine congrArg (callC ((tslot v).wait to p (IoFutexImpl.bits32 Io_Event.waiting)) >>= ·)
    (funext fun r => ?_)
  rcases r with e | _
  · rfl
  simp only [bind_assoc]
  refine congrArg (atomicLoadAsC Io_Event .acquire 4 p >>= ·) (funext fun x => ?_)
  cases x
  · rfl
  · simp only [ioEventTimedCode, past, callC_bind, callC_pure, bind_assoc, pure_bind]
    refine congrArg (callC (Io_Timeout_toDurationFromNow dl v) >>= ·) (funext fun r => ?_)
    cases r with
    | none => rfl
    | some d =>
      have hd : (liftM (optPayload (some d)) :
        CM Tgt Io_Event_waitTimeoutLocals Io_Clock_Duration) = pure d := rfl
      simp only [Option.isSome_some, ↓reduceIte, hd, Option.elim_some, pure_bind]
      by_cases h : Zig.le true d.raw.nanoseconds (0 : BitVec 96) = true <;>
        simp only [h, ↓reduceIte] <;> rfl
  · rfl

section Impl

variable (F : IoFutexImpl Tgt) (hFt : F.TimedWord Io_Timeout TEnds)

/-- What the vtable of `v` must hold for the wait with a timeout: the three futex slots' functions. -/
def timedEnv (v : EventReuse.Io) : FAssn := F.Env slots v ⋆ IoFutexImpl.TimedEnv hFt tslot v

/-- **std's translated `Io.Event` is an event with a wait that can time out** (`EventTimedImpl`),
over every implementation `F` of the futex contract behind the vtable that has a wait with every
timeout at a word next to a lock, and every clock (`clock`). -/
def ioEventTimed (V : IoClocks Io_Clock) (R : FAssn) :
    EventTimedImpl Tgt EventReuse.Io (TOk V) TEnds (TExpired V) :=
  ioEventTimedCode.implOf F (ioEvent F) (timedEnv F hFt)
    (fun v => (F.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent hFt tslot v))
    (clock V R) <| IoEventTimedCode.loops_ok hFt
      (fun _ _ h to p e n => IoFutexImpl.timedEnv_wait h.right to p e n)
      (toDl := Io_Timeout_toDeadline) (again := Io_Event_waitTimeout.again19)
      ⟨fun to p v => by
        show (do
          let dl ← callC (Io_Timeout_toDeadline to v)
          Zig.loop (Io_Event_waitTimeout.loop19 p v to dl) Io_Event_waitTimeout.again19) = _
        simp only [loop_eq]
        rfl, rfl, fun _ => rfl⟩
      (TDeadline V) (fun v to h => toDeadline_spec v to h) fun v to dl h => past_spec v to dl h

end Impl

end EventReuse.Spec
