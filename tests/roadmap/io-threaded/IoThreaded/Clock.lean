import IoThreaded.Twice
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Std.IoTimeout

/-!
# `Io.Threaded`'s futex wait with a timeout, over its own clock (0.16.0, 0.17.1)

The slot `futexWait` of `Io.Threaded` with any `Io.Timeout`, down to the OS rows. The slot turns the
timeout into nanoseconds (`dur`): none for no timeout, a duration as it is, and for a deadline the time
left until it on the clock of the slot `now`, which `Io.Threaded` reads through its own vtable. It clamps
them to a `u64` and waits on the futex for them.

* `now_ct`: `Io.Threaded.now` gives the next read of the OS clock (OSK-01). `clock v` is all that a
  thread needs for that (`IoClockSlot.State`), with the thread's `Thread.current` next to it: the slot,
  the count of the clock reads, the address of the `Io.Threaded` and the plain mode. `clock_of_slot`:
  a part with these has it, whatever the clocks are.
* `dur_spec`: the nanoseconds of every timeout with `FutOk`. Its clock is one of OSK-01 (std's CPU clocks
  are not), and its deadline minus every reading of the clock is an `i96`. `TimedRuns.lean` has a run for each
  of the two that shows why.
* `timedWord`: so `futexWait` is the contract's wait with a timeout next to a lock
  (`IoFutexImpl.TimedWord`), for every timeout with `FutOk`. The proof is the library's, for the code
  structure (`ThreadedFutexCode.timedWord`).
* `timedSlot_meets`: the vtable's function is that wait in every memory where its userdata is an aligned
  address.

The clocks may go back here: no order of two reads is used, only that each reading fits a `timespec`
(`Os.Env.ClockLt`, a part of OSK-01). One text for every version and OS.
-/

namespace IoThreaded.Clock

open Zig Zig.Conc Zig.FAssn Zig.Os IoThreaded.Slots IoThreaded.Futex IoThreaded.Client

variable [Os.HasEnv]

/-! ## The clock -/

/-- The clock of the OS that `Io.Threaded` reads for a clock of `std.Io` (`Io.Threaded.clockToPosix`).
The CPU clocks are outside OSK-01. -/
def osClock : Io_Clock → Option Os.Clock
  | .real => some .real
  | .awake => some .awake
  | .boot => some .boot
  | .cpu_process | .cpu_thread => none

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

set_option maxHeartbeats 1000000 in
/-- **`Io.Threaded.nowPosix`** gives the next read of the clock, in nanoseconds. -/
theorem nowPosix_ct {c : Io_Clock} {k : Os.Clock} {n : Nat} (hk : osClock c = some k)
    (hl : HasEnv.env.clock k n < timespecLimit) :
    CTriple (clockOwn n ⋆ plain) (Io_Threaded_nowPosix c)
      (fun r => ⟪nanos r = HasEnv.env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ plain) := by
  have hs := toNat_secOf hl
  have hn := toNat_nsecOf (HasEnv.env.clock k n)
  unfold timespecLimit at hl
  cases c <;> cases hk <;>
    fsym [Auto.intCast_nonneg_step, Auto.mul_nonneg_step, Auto.add_nonneg_step]

theorem now_ct {c : Io_Clock} {k : Os.Clock} {n : Nat} {t : Ptr} (hk : osClock c = some k)
    (hl : HasEnv.env.clock k n < timespecLimit) :
    CTriple (clockOwn n ⋆ (ptrAligned t 8 ⋆ plain)) (Io_Threaded_now (some t) c)
      (fun r => ⟪nanos r = HasEnv.env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ (ptrAligned t 8 ⋆ plain)) := by
  unfold ptrAligned
  fsym [nowPosix_ct hk hl]

/-- `Io.Threaded.now` in the program's function table. -/
def fnow : Ptr := ⟨some 89, 0⟩

/-- The slot `now` of the `Io` value `v`: the program's one function of the type is `Io.Threaded`'s. -/
def clockSlot (v : Slots.Io) : IoClockSlot Tgt Io_Clock Io_Timestamp where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  off := 704
  call f a := if f == fnow then Io_Threaded_now a.1 a.2 else throw .illegal

/-- std's translated `Io.Clock.now` is the slot's clock read. -/
theorem now_eq (v : Slots.Io) (c : Io_Clock) : Io_Clock_now c v = (clockSlot v).now c := by
  simp only [Io_Clock_now, clockSlot, fnow, IoClockSlot.now, IoVtable.read, fsym_norm,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_ite, Norm.ite_bind, bind_assoc, pure_bind, map_bind, bind_pure]
  rfl

/-- The clocks that `Io.Threaded` answers: those of OSK-01, and their readings. -/
def threadedClocks : IoClocks Io_Clock :=
  ⟨fun c => (osClock c).isSome, fun _ => FitsTimespec⟩

/-- What a call of `Io.Threaded.now` uses besides the slot. -/
def reads (v : Slots.Io) : FAssn :=
  FAssn.ex clockOwn ⋆ (ptrAligned (v.userdata.getD ⟨none, 0⟩) 8 ⋆ plain)

/-- What a thread needs to wait with a timeout over `v` (module doc). -/
def clock (v : Slots.Io) : FAssn :=
  (clockSlot v).State threadedClocks nanos (idleCell 0 ⋆ reads v)

theorem now_spec (v : Slots.Io) (k : Io_Clock) (hk : threadedClocks.on k) :
    CTriple (clock v) ((clockSlot v).now k)
      (fun t => ⟪threadedClocks k t.nanoseconds.toInt⟫ ⋆ clock v) :=
  (clockSlot v).now_spec threadedClocks nanos _ k hk

/-- **`Io.Threaded`'s clock is one**, at the clocks of OSK-01, when their readings fit a `timespec`. -/
theorem clock_of_slot (hlt : HasEnv.env.ClockLt) {p vt : Ptr} {r : Res}
    (h : (idleCell 0 ⋆ (clockSlot ⟨some p, vt⟩).Slot 704 fnow ⋆ reads ⟨some p, vt⟩) r) :
    clock ⟨some p, vt⟩ r :=
  IoClockSlot.state_frame _ r <| sep_mono_right (fun _ hr =>
    ⟨fnow, clockRead_of_read hlt fun _ _ _ hk => now_ct hk (hlt _ _), hr⟩) h

/-! ## The timeout in nanoseconds -/

/-- The timeout in nanoseconds; none for a value with an undefined part. -/
def dec : Io_Timeout → Option (IoTimeout Io_Clock)
  | .none => some .none
  | .duration d => some (.duration d.clock d.raw.nanoseconds.toInt)
  | .deadline t => some (.deadline t.clock t.raw.nanoseconds.toInt)
  | .undef_duration _ _ | .undef_deadline _ _ => none

/-- `Io.Threaded` can turn the timeout into nanoseconds (module doc). -/
def FutOk (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.OkFutex threadedClocks

/-- The timeout can end the wait. -/
def TEnds (to : Io_Timeout) : Prop := to ≠ .none

/-- The nanoseconds that `futexWait` waits for. -/
def dur (v : Slots.Io) (to : Io_Timeout) : ConcM Tgt (Option (BitVec 64)) := do
  match ← Io_Timeout_toDurationFromNow to v with
  | none => pure none
  | some d => do
    let n ← ConcM.liftMem (StateT.lift (Io_Duration_toNanoseconds d.raw))
    let u ← ConcM.liftMem (StateT.lift (math_lossyCast__anon_c41f1d46f166 n))
    pure (some u)

theorem dur_spec (v : Slots.Io) (to : Io_Timeout) (h : FutOk to) :
    CTriple (clock v) (dur v to) (fun ns => ⟪ns.isSome = true ↔ TEnds to⟫ ⋆ clock v) := by
  obtain ⟨t, ht, hok⟩ := h
  cases to <;> cases ht <;>
    simp only [dur, Io_Timeout_toDurationFromNow, Io_Timeout.tag, Io_Timeout.get_deadline,
      Io_Timeout.get_duration, Io_Clock_Timestamp_durationFromNow, now_eq, Io_Timestamp_durationTo]
  · fsym
    simp [TEnds]
  · fsym
    all_goals simp [TEnds]
  · obtain ⟨hon, hf⟩ := hok
    fsym [now_spec v _ hon]
    all_goals first | exact absurd (hf _ ‹_›).sub.1 ‹_› | simp [TEnds]

/-- **`Io.Threaded`'s `futexWait` with a timeout is the contract's wait** next to a lock. -/
noncomputable def timedWord (v : Slots.Io) : futex.TimedWord Io_Timeout TEnds FutOk (clock v) :=
  Futex.code.timedWord (dur v) (dur_spec v)

/-! ## The slot -/

/-- The slot `futexWait` of the `Io` value `v`, called with any timeout: `Io.Threaded`'s function. -/
def tslot (v : Slots.Io) : IoTimedSlot Tgt Io_Timeout where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := if f == fc then Io_Threaded_futexWait a.1 a.2.1 a.2.2.1 a.2.2.2 else throw .illegal

/-- std's translated `Io.futexWaitTimeout` is the slot's wait with that timeout, on an event's word and
on a `u32`, as a condition's epoch. -/
theorem twait_eq (v : Slots.Io) (p : Ptr) (to : Io_Timeout) :
    (∀ e : Io_Event, Io_futexWaitTimeout__anon_789ef504e0d5 v p e to =
      (tslot v).wait to p (IoFutexImpl.bits32 e)) ∧
    ∀ e : BitVec 32, Io_futexWaitTimeout__anon_e7b2900e549d v p e to = (tslot v).wait to p e := by
  refine ⟨fun e => ?_, fun e => ?_⟩ <;>
  · simp only [Io_futexWaitTimeout__anon_789ef504e0d5, Io_futexWaitTimeout__anon_e7b2900e549d, tslot, fc,
      IoTimedSlot.wait, IoVtable.read, fsym_norm, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc, pure_bind, map_bind,
      bind_pure]
    rfl

/-- **`Io.Threaded`'s `futexWait` meets the contract** where its userdata is an aligned address and its
`Io` value is the one that the program waits with. -/
theorem timedSlot_meets {p vt : Ptr} (hio : Io_Threaded_io p = pure ⟨some p, vt⟩) :
    IoFutexImpl.TimedSlot (timedWord ⟨some p, vt⟩) (tslot ⟨some p, vt⟩) fc (ptrAligned p 8) where
  wait m hm to q e n := by
    obtain ⟨x, h0, h7, h1, h2⟩ := ptrAligned.check8 (Tgt := Tgt) (α := Except ErrName Unit)
      (n := n) hm
    show Io_Threaded_futexWait (some p) q e to n m =
      (dur ⟨some p, vt⟩ to >>= fun ns => Io_Threaded_Thread_futexWait q e ns) n m
    simp only [Io_Threaded_futexWait, StateT.run'_eq, StateT.run_bind,
      CNorm.run_callMC, bind_assoc, pure_bind, map_bind]
    rw [h1]
    simp only [h0, h7, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, bind_assoc, map_bind, Option.forM]
    rw [h2]
    simp only [optPtrUnwrap, hio, dur, fsym_norm, CNorm.run_callC, bind_assoc, pure_bind, bind_pure]
    refine congrArg (fun k => (Io_Timeout_toDurationFromNow to ⟨some p, vt⟩ >>= k) n m)
      (funext fun d => ?_)
    cases d <;> simp only [bind_assoc, pure_bind] <;> rfl
  persistent := ptrAligned_persistent p 8

end IoThreaded.Clock
