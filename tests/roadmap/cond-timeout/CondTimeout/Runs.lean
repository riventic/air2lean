import CondTimeout.Client
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Sep.Sync.IoFutexTimed
import ZigLean.Conc.RunResult

/-!
# Runs of std's `Io.Condition.waitTimeout` of Zig 0.17.1 through a vtable

The programs run over `io`, whose vtable is global 0. Its futex wait without a timeout and its wake
are the hand model's; with a timeout the wait is the OS model's timed futex wait (`Os.futexWait`),
whose expiry returns normally, as the slot's type `Cancelable!void` says. Its clock always reads the
same time, a parameter; `tick_run` has a clock that counts. A run's `outcome` has the writes of the condition's state, as pairs
`(waiters, signals)`.

* `timeout_run`: the wait times out, and the waiter takes its registration back.
* `absorbed_run`: the producer signals after the waiter's last look at the state. The wait still
  gives `error.Timeout`, and the signal goes with the waiter: `(1, 1)` becomes `(0, 0)`. So the caller
  must look at its predicate again, as `handoff` does (`handoff_expired`); a client that takes
  `error.Timeout` as "nobody signaled" is wrong (`assume_run`).
* `kept_run`: two waiters and one signal. The one that times out leaves the signal to the other:
  `(2, 1)` becomes `(1, 1)`, and both receivers end.
* `woken_run`: the waiter is woken before its deadline.
* `leftover_run`: a timed futex wait that starts with a wake left over from an earlier wait. It queues
  all the same, and at its next turn it returns as woken, an ordinary early return. It takes only its
  own wake: another thread's wake and another thread's queue entry stay.
* `tick_env`, `tick_clock`: over a clock that counts in the program's memory (`tickCall`), the start
  memory has all that `Client.lean`'s results ask for, with a clock whose state is not empty.
  `tick_safe` is the result for this memory, and `tick_run` its wait that times out.
* `clock_overflow`: with a clock at the greatest `i96`, a timeout of 1 ns overflows in std's
  `Io.Timestamp.addDuration`. So the contract of a wait with a timeout needs a range of the clock.
-/

namespace CondTimeout.Runs

open Zig Zig.Conc Zig.FAssn CondTimeout CondTimeout.Spec CondTimeout.Client

/-- The vtable's functions: `futexWait`, `futexWaitUncancelable`, `futexWake`, `now`. -/
def fc : Ptr := ⟨some 1000, 0⟩
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩
def fn : Ptr := ⟨some 1003, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

/-- `futexWait`: with a timeout the OS model's timed wait, whose every return is normal. -/
def waitCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) (t : Io_Timeout) :
    ConcM Tgt (Except ErrName Unit) :=
  if f == fc then
    match t with
    | .none => IoFutexImpl.hand.waitCancelable ⟨⟩ p x
    | _ => IoFutexImpl.osWaitTimed ⟨⟩ p x
  else throw .illegal

/-- The clock that always reads `now`. -/
def nowCall (now : BitVec 96) (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) : ConcM Tgt Io_Timestamp :=
  if f == fn then pure ⟨now⟩ else throw .illegal

@[reducible] def extAt (now : BitVec 96) : Ext := ⟨waitCall, handCall, nowCall now⟩

/-- The `Io` whose vtable is global 0. -/
def io : CondTimeout.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes from its start to its slot `now`, the last one that the programs read. -/
def vtBytes : Array Byte :=
  ⟨List.replicate 96 .undef ++ ((Enc.encode fc).toList ++ ((Enc.encode fw).toList ++
    ((Enc.encode fk).toList ++ (List.replicate 584 .undef ++ (Enc.encode fn).toList))))⟩

/-- The vtable, and a `Box` at its start values, which are zeros. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(vtBytes, 8, .constGlobal), (Array.replicate 24 (.int 0), 4, .global)]

/-- The `Box`, global 1. Its condition is at 4, with the state first. -/
def box (off : Int := 0) : Ptr := ⟨some 1, off⟩

/-- The deadline `d` of the clock `awake`. -/
def at_ (d : BitVec 96) : Io_Timeout := .deadline ⟨⟨d⟩, .awake⟩

/-- `d` nanoseconds of the clock `awake`. -/
def after (d : BitVec 96) : Io_Timeout := .duration ⟨⟨d⟩, .awake⟩

section
variable [Ext]

/-- One wait with the timeout `t`: the result of `receive`, with a producer that signals. -/
def mainWait (t : Io_Timeout) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← receive box io t
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- As `mainWait`, by a client that takes `error.Timeout` as "nobody signaled": it then locks the mutex
and takes for granted that `ready` is `false`. -/
def mainAssume (t : Io_Timeout) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← receive box io t
    if r matches .error "Timeout" then
      Io_Mutex_lockUncancelable box io
      if ← ConcM.liftMem (Zig.load Bool 1 (box 20)) then throw .unreachable
      Io_Mutex_unlock box io
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- The two receivers of `mainTwo`: with `true` the one that waits with the timeout `t`, which
passes its wake-up on when it did not time out. -/
def receiver (t : Io_Timeout) : Tgt → ConcM Tgt Unit
  | .producer (p, v, true) => do
    match ← receive p v t with
    | .ok _ => Io_Condition_signal (p.add 4) v
    | .error _ => pure ()
  | .producer (p, v, false) => discard (receiveUncancelable p v)

/-- Two receivers, a signal without a value, and the producer. -/
def mainTwo : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, true))) with
  | .error e => pure (.error e)
  | .ok a =>
    match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
    | .error e => pure (.error e)
    | .ok b =>
      Io_Condition_signal (box 4) io
      producer box io false
      let _ ← ConcM.sync (Tgt := Tgt) (.join a)
      let _ ← ConcM.sync (Tgt := Tgt) (.join b)
      pure (.ok 0)

/-- A run from the globals `gs` whose schedule's first choices are `l` (then option 0). -/
def run (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt (Except ErrName (BitVec 32)))
    (l : List Nat) (gs := gs) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main (Mem.ofGlobals .fresh gs)

end

/-- The bytes' little-endian value. -/
def value (bs : Array Byte) : Nat :=
  bs.foldr (fun b a => a * 256 + match b with | .int v => v.toNat | _ => 0) 0

/-- The result of a run, and the writes of the condition's state as `(waiters, signals)`. -/
def outcome (r : Result (Except ErrName (BitVec 32) × Mem)) :
    Option (Except ErrName Nat × List (Nat × Nat)) :=
  match r.run with
  | some (.ok (v, m)) => some (v.map (·.toNat),
      match m.atomics.find? fun l => l.block == 1 && l.off == 4 with
      | some l => l.msgs.toList.map fun x => (value x.bytes % 65536, value x.bytes / 65536)
      | none => [])
  | _ => none

attribute [local zig_run] handCall waitCall nowCall mainWait mainAssume receiver mainTwo run

/-- **The wait times out**: the clock is at the deadline. -/
theorem timeout_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 5)) []) =
      some (.error "Timeout", [(0, 0), (1, 0), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A signal goes with the waiter that times out**. -/
theorem absorbed_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 5)) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1]) =
      some (.error "Timeout", [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`error.Timeout` does not say that nobody signaled**: by the same schedule the client that takes it
so fails. -/
theorem assume_run : letI := extAt 5
    Witness.errOf (run dispatch (mainAssume (at_ 5)) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1]) =
      some .unreachable := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The waiter that times out leaves the signal to the other one**. -/
theorem kept_run : letI := extAt 5
    outcome (run (receiver (at_ 5)) mainTwo [0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2,
      0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2,
      0, 0, 0, 0, 1, 1, 0, 1]) =
      some (.ok 0, [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The waiter is woken** before its deadline. -/
theorem woken_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 9)) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 1]) =
      some (.ok 7, [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`handoff` receives the value** also when its first wait times out. -/
theorem handoff_expired : letI := extAt 5
    Witness.okVal (run dispatch (handoff io false (at_ 5)) []) = some 7 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- A memory where thread 0 has a wake left over, thread 1 a wake of its own, and thread 2 is asleep
at the condition's epoch. -/
def leftover : Mem :=
  let m := Mem.ofGlobals .fresh gs
  { m with woken := #[0, 1], waiters := #[(2, m.wordKey 1 8)] }

/-- **A wake left over from an earlier wait** ends a timed futex wait early (`FCond.MStep.queue`, then
`FCond.MStep.expire`), and is nobody else's: the wake of thread 1 and the sleep of thread 2 stay. -/
theorem leftover_run : letI := extAt 5
    ((Sched.run ⟨.any, .available⟩ dispatch 10 (fun _ => 0) (Os.futexWait (box 8) 0 true)
      leftover).run.map fun r => r.map fun (x, m) =>
        (x, m.woken, m.waiters == leftover.waiters)).bind Except.toOption =
      some (.woken, #[1], true) := by
  decide +kernel

/-- **A clock without a range breaks the wait**: `now + 1` overflows `i96`. -/
theorem clock_overflow : letI := extAt (BitVec.intMax 96)
    Witness.errOf (run dispatch (handoff io false (after 1)) []) = some .overflow := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-! ## A clock with a state of its own -/

/-- The clock's counter, global 2. -/
def ticks : Ptr := ⟨some 2, 0⟩

/-- `tickCall`'s clocks: every clock, and the range of each. -/
def tickV : IoClocks Io_Clock := ⟨fun _ => True, fun _ t => 0 ≤ t ∧ t ≤ 2 ^ 62⟩

/-- The counter after a read. -/
def next (v : BitVec 64) : BitVec 64 := if v.toNat < 2 ^ 62 then v + 1 else v

theorem next_le {v : BitVec 64} (h : v.toNat ≤ 2 ^ 62) : (next v).toNat ≤ 2 ^ 62 := by
  unfold next; split
  · rw [BitVec.toNat_add]; simp; omega
  · exact h

theorem next_mem (k : Io_Clock) {v : BitVec 64} (h : v.toNat ≤ 2 ^ 62) :
    tickV k ((next v).setWidth 96).toInt := by
  have := next_le h
  simp only [tickV, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]; omega

/-- A clock in the program's memory: each read adds a nanosecond to its counter, up to 2^62. The
counter is not atomic, so a second thread that read the clock would race. -/
def tickCall (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) : ConcM Tgt Io_Timestamp :=
  if f == fn then do
    let v ← ConcM.liftMem (Zig.load (BitVec 64) 8 ticks)
    ConcM.liftMem (Zig.store 8 ticks (next v))
    pure ⟨(next v).setWidth 96⟩
  else throw .illegal

@[reducible] def tickExt : Ext := ⟨waitCall, handCall, tickCall⟩

attribute [local instance] tickExt

/-- `gs` and the clock's counter. -/
def gsT : List (Array Byte × Nat × BlockKind) := gs ++ [(Array.replicate 8 (.int 0), 8, .global)]

/-- The state of `tickCall`'s clocks: the counter. -/
def tickR : FAssn := FAssn.ex fun v : BitVec 64 => ⟪v.toNat ≤ 2 ^ 62⟫ ⋆ up (pts ticks 8 v)

theorem tick_spec (ud : Option Ptr) :
    FnSpec (clockReadPre ud tickR)
      (clockReadIn (fun k (t : Io_Timestamp) => tickV k t.nanoseconds.toInt) tickR)
      fun a => extCall (Ext.call2 fn a.1 a.2) := by
  rintro ⟨u, k⟩
  unfold clockReadPre clockReadIn tickR
  show CTriple _ (tickCall fn u k) _
  simp only [tickCall, beq_self_eq_true, ↓reduceIte]
  fsym [next_le, next_mem]
  exact (next_mem k ‹_›).2

/-- The waits of `waitCall` are waits with every timeout next to a lock, for the hand model's words. -/
def handTimed : (IoFutexImpl.hand : IoFutexImpl Tgt).TimedWord Io_Timeout fun to => to ≠ .none where
  wait
    | .none => IoFutexImpl.hand.waitCancelable
    | _ => IoFutexImpl.osWaitTimed
  wait_wp to := by
    cases to
    · simpa using IoFutexImpl.hand_cancelWord
    all_goals simpa using IoFutexImpl.osWaitTimed_waitAt IoFutexImpl.hand

/-- `handTimed` next to this clock, which it does not read. -/
def tickTimed (v : CondTimeout.Io) :
    (IoFutexImpl.hand : IoFutexImpl Tgt).TimedWord Io_Timeout (fun to => to ≠ .none) (fun _ => True)
      (clock tickV tickR v) :=
  handTimed.frame _

theorem fc_slot :
    IoFutexImpl.TimedSlot (tickTimed io) (tslot io) fc where
  wait _ _ to p e n := by cases to <;> rfl

/-- A slot's function in `io`'s vtable. -/
theorem slot (σ : Placement) (S : IoVtable) (hS : S.vt = ⟨some 0, 0⟩) (o : Nat) (f : Ptr)
    (ho : o % 8 = 0) (hs : o + 8 ≤ vtBytes.size)
    (hf : vtBytes.extract o (o + 8) = Enc.encode f) :
    (Mem.ofGlobals σ gsT).Knows (S.Slot o f) :=
  IoVtable.slot_of_global (j := 0) (v := 0) rfl (by decide) (by decide) hS (by simpa using ho)
    (by simpa using hs)
    (by simpa using (congrArg Enc.decode hf).trans (LawfulEnc.decode_encode _))

theorem hand_slots : (IoFutexImpl.hand : IoFutexImpl Tgt).Slots (slots io) fw fk :=
  { wait := fun _ _ _ _ _ => rfl, wake := fun _ _ _ _ _ => rfl }

theorem slots_known (σ : Placement) : (Mem.ofGlobals σ gsT).Knows ((slots io).Known fw fk) :=
  .sep ((slots io).slot_persistent _ _)
    (slot σ (slots io).toIoVtable rfl 104 fw (by decide) (by decide +kernel) (by decide +kernel))
    (slot σ (slots io).toIoVtable rfl 112 fk (by decide) (by decide +kernel) (by decide +kernel))

theorem fc_known (σ : Placement) : (Mem.ofGlobals σ gsT).Knows ((tslot io).Slot (tslot io).offWait fc) :=
  slot σ (tslot io).toIoVtable rfl 96 fc (by decide) (by decide +kernel) (by decide +kernel)

/-- **The start memory has the futex slots that `Client`'s results ask for**. -/
theorem tick_env (σ : Placement) :
    (Mem.ofGlobals σ gsT).Knows (timedEnv IoFutexImpl.hand tickTimed io) :=
  .sep (IoFutexImpl.env_persistent _ slots io) (hand_slots.env .emp (slots_known σ))
    (fc_slot.env .emp (fc_known σ))

/-- **The start memory has the clock's state**: the slot `now` and the counter. -/
theorem tick_clock (σ : Placement) :
    (Mem.ofGlobals σ gsT).Has (clock tickV tickR io) := by
  have h : (Mem.ofGlobals σ gsT).Has (up (pts ticks 8 (0 : BitVec 64))) :=
    .of_global (by decide) (j := 2) rfl (by decide +kernel)
      ((congrArg Enc.decode (show Array.replicate 8 (.int 0) = Enc.encode (0 : BitVec 64) by
        decide +kernel)).trans (LawfulEnc.decode_encode _)) (by decide) (by decide)
  refine (h.sep_known ((clockSlot io).slot_persistent _ _)
    (slot σ (clockSlot io).toIoVtable rfl 704 fn (by decide) (by decide +kernel) (by decide +kernel))).mono
    fun r hr => ⟨fn, clockReadOn_of_pre (tick_spec _), sep_mono_right (fun r h => ⟨0, sep_lift.2 ⟨by decide, h⟩⟩) hr⟩

/-- **No run of `handoff` over this `Io` gives an error**, for every timeout without overflow. -/
theorem tick_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} (all : Bool) {to : Io_Timeout} (hto : TOk tickV to) {e : Error}
    (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff io all to) (Mem.ofGlobals σ gsT)).run ≠ some (.error e) :=
  handoff_safe IoFutexImpl.hand_cancelWord (fun _ _ _ _ => trivial) env henv (by decide +kernel)
    (tick_env σ) (tick_clock σ) (fun _ _ _ _ _ _ _ => trivial) all hto he

/-- A nanosecond on this clock is a timeout without overflow. -/
theorem after_ok : TOk tickV (after 1) := by
  refine ⟨_, rfl, trivial, fun s hs => ?_⟩
  simp only [tickV, IoTimeout.Fits] at *
  exact ⟨by simp; omega, fun v hv => by simp; omega⟩

attribute [local zig_run] next tickCall

/-- **The wait times out** by this clock's own time: two of its reads are a nanosecond apart. -/
theorem tick_run :
    outcome (run dispatch (mainWait (after 1)) [] gsT) =
      some (.error "Timeout", [(0, 0), (1, 0), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end CondTimeout.Runs
