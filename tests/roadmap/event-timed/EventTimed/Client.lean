import EventTimed.Runs
import EventTimed.Spec
import Proofs.Shared.EventOnce.Code

/-!
# `once` under every schedule

`once` of `event_timed.zig` waits with a timeout for the event that its task sets. `onceCode` is its
generated code as an instance of `EventOnce.OnceCode`, over std's event (`Spec.timedEvent`), for each
translation of `check.sh`.

* `once_spec`, `once_safe`: for every timeout `ns` and every schedule, a run that completes gives 0, 2 or
  3, and no schedule gives an error. 1 never comes: it is a wait that returned with the event not set.
* The hypotheses are those of the event's contract: a clock value fits a `timespec` (`ClockLt`, premise
  OSK-01), and the readings of the timer's clock are in a range `V` in which the elapsed time fits
  (`ElapsedFits`). The spawn does not fail.
* `once_spec_osk`, `once_safe_osk`: the same results under the premises. OSK-03 (`ClockFits`) gives a
  range: the readings of the timer's clock are at most `2^64 - 10^9` ns.
* `hypotheses_hold`: the two premises hold together, for the environment of the runs.
* `results_reached`: each of 0, 2 and 3 is the result of a run in that environment, so no stronger
  statement about the result holds.
* `no_lock_code`: `once` has no mutex, and its protocol has none: no thread is ever in a lock's code.
-/

namespace EventTimed.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Os EventTimed EventTimed.Spec EventTimed.Runs

section Code

variable [HasEnv]

/-- The end of the read's block. Its name is the number of an instruction, which differs between the
versions. -/
@[match_pattern] abbrev brRead : onceExit := by first | exact .br21 | exact .br22

/-- `once`'s match after its read: at the end of the block, the join. -/
def kRead (t : ThreadId) : onceExit → CM Tgt onceLocals onceExit
  | brRead => EventOnce.joinOf .ret (·.r) t
  | e => pure e

/-- `once`'s match after its wait: at the end of the block, the read. -/
def kWait (p : Ptr) (t : ThreadId) : onceExit → CM Tgt onceLocals onceExit
  | .br12 => EventOnce.readOf Thread_ResetEvent_isSet (·.r) (fun v s => { s with r := v })
    brRead kRead p t
  | e => pure e

/-- `once`'s match on its exit. -/
def finM : onceExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

/-- `setter`'s match on its exit. -/
def finS : setterExit → ConcM Tgt Unit
  | .ret => pure ()

/-- The start value of `once`'s `Box`. -/
abbrev box0 : Box := { e := { impl := { state := { raw := 0 } } } }

/-! The code equations, over the contract's operations, stated before the instance: as its fields, their
`rfl`s unfold the contract. -/

omit [HasEnv] in
theorem dispatch_setter (p : Ptr) : dispatch (.setter p) = (fun _ => ()) <$> setter p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (setter p)

variable {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt) (elapsedFits : ElapsedFits V Timer.clk)

theorem setter_eq (p : Ptr) (io : Io) : setter p =
    EventOnce.setOf (σ := setterLocals) (timedEvent hv elapsedFits).set .ret finS p io := by
  rw [show (timedEvent hv elapsedFits).set = fun p _ => Thread_ResetEvent_set p from rfl]
  simp only [setter, EventOnce.setOf, pure_bind]
  rfl

theorem kWait_eq (p : Ptr) (t : ThreadId) : kWait p t .br12 =
    EventOnce.readOf (timedEvent hv elapsedFits).isSet (·.r) (fun v s => { s with r := v }) brRead
      kRead p t := by
  rw [show (timedEvent hv elapsedFits).isSet = Thread_ResetEvent_isSet from rfl]
  rfl

/-- What follows a wait that returned (`ok`) is read off the code: 0.14.1 reads the empty payload, 0.15.2
does not. -/
theorem once_eq (ns : BitVec 64) : ∃ ok, (∀ io, once ns =
    EventOnce.onceOf box0 (fun a => .setter a.1)
      (fun p io => (timedEvent hv elapsedFits).waitTimeout p io ns) (fun v s => { s with r := v }) .ret
      ok .br12 kWait finM (fun p => { (default : onceLocals) with s := p }) (·.s) io) ∧
    ok (.ok ()) = pure .br12 := by
  rw [show (fun p io => (timedEvent hv elapsedFits).waitTimeout p io ns) =
    fun p _ => Thread_ResetEvent_timedWait p ns from rfl]
  simp only [once, EventOnce.onceOf, pure_bind]
  constructor
  constructor
  · intro _; rfl
  · rfl

/-- **`once(ns)`'s code**, over std's event with `timedWait`. -/
def onceCode (ns : BitVec 64) : EventOnce.OnceCode Tgt Io (timedEvent hv elapsedFits) ns where
  setter p _ := setter p
  setter_eq := ⟨setterLocals, setterExit, inferInstance, .ret, finS, setter_eq hv elapsedFits, rfl⟩
  sw a := .setter a.1
  argOf
    | .setter p => some (p, ⟨⟩)
  dispatch := dispatch
  dispatch_eq tgt a h := by cases tgt; cases h; exact dispatch_setter _
  β := Box
  z := box0
  main _ := once ns
  main_eq := let ⟨ok, h, hok⟩ := once_eq hv elapsedFits ns
    ⟨onceLocals, onceExit, .ret, ok, .br12, brRead, kWait, kRead, finM,
      fun p => { (default : onceLocals) with s := p }, (·.s), (·.r), fun v s => { s with r := v },
      h, hok, kWait_eq hv elapsedFits, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl⟩

end Code

section Results

variable [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt)
  (elapsedFits : ElapsedFits V Timer.clk) (inRange : ∀ i, V Timer.clk (HasEnv.env.clock Timer.clk i))
  (env : Zig.Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
  (ns : BitVec 64)

omit [HasEnv] in
/-- The start memory has the clock's state. -/
theorem start_clock {env : Os.Env} (h : ∀ i, V Timer.clk (env.clock Timer.clk i)) :
    (Mem.ofGlobals σ []).Has (clockIn env V Timer.clk) :=
  .clockIn (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ []).1) fun i _ => h i

include hv elapsedFits inRange henv

/-- **`once(ns)` gives 0, 2 or 3 under every schedule** (module doc). -/
theorem once_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (once ns) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 2 ∨ v = .ok 3 :=
  (onceCode hv elapsedFits ns).run_spec ⟨⟩ (gs := []) (V := emp) (by decide) (fun _ h => h)
    (fun _ h => h) .emp (start_clock inRange) (fun _ _ _ _ _ _ _ => trivial) trivial env henv h

/-- **No run of `once(ns)` gives an error**: no data race, no deadlock, no use of the event after its end,
no panic of the timer. As in every client, a stack overflow is not excluded. -/
theorem once_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (once ns) (mem0 σ)).run ≠ some (.error e) :=
  (onceCode hv elapsedFits ns).run_safe ⟨⟩ (gs := []) (V := emp) (by decide) (fun _ h => h)
    (fun _ h => h) .emp (start_clock inRange) (fun _ _ _ _ _ _ _ => trivial) trivial env henv he

end Results

section Premise

variable [HasEnv] (hv : HasEnv.env.ClockLt) (hf : HasEnv.env.ClockFits) (env : Zig.Env)
  (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} (ns : BitVec 64)

include hv hf henv

/-- `once_spec` under the premises on the clocks: OSK-01 (`ClockLt`) and OSK-03 (`ClockFits`). -/
theorem once_spec_osk {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (once ns) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 2 ∨ v = .ok 3 :=
  once_spec hv (.fitsU64 Timer.clk) (hf.reading rfl) env henv ns h

/-- `once_safe` under the same premises. -/
theorem once_safe_osk {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (once ns) (mem0 σ)).run ≠ some (.error e) :=
  once_safe hv (.fitsU64 Timer.clk) (hf.reading rfl) env henv ns he

end Premise

/-- **The premises on the clocks hold together**, for the environment of the runs. -/
theorem hypotheses_hold : steady.ClockLt ∧ steady.ClockFits := (Timer.steadyClock_osk _).2

/-- **Each result of `once_spec` is reached** in that environment: what holds of the result of every run
holds of 0, 2 and 3. -/
theorem results_reached {R : Except ErrName (BitVec 32) → Prop}
    (h : ∀ ns fuel o v m, (Sched.run ⟨.any, .available⟩ dispatch fuel o (@once ⟨steady⟩ ns)
      (mem0 .fresh)).run = some (.ok (v, m)) → R v) : R (.ok 0) ∧ R (.ok 2) ∧ R (.ok 3) := by
  have key : ∀ {ns l n}, Witness.okVal (onceRun steady ns l) = some n → R (.ok (BitVec.ofNat 32 n)) := by
    intro ns l n hr
    obtain ⟨v, m, hv, rfl⟩ := Witness.okVal_eq_some.mp hr
    simpa using h _ _ _ _ _ hv
  exact ⟨key timeout_run, key late_set_run, key returned_run⟩

/-- **The protocol of `once` has no lock**: no thread is in a lock's code in any state of it. -/
theorem no_lock_code [TlsSite] {taskOf : Tgt → Option Ptr} {G : ThreadId → EventOnce.Gh} {m : Mem}
    (hi : (EventOnce.proto taskOf).inv G m) (u : ThreadId) : (EventOnce.L.ph (G u)).busy = false :=
  let ⟨_, hL, _⟩ := hi
  hL.not_busy FLock.noWord_hasWord u

end EventTimed.Client
