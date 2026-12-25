import IoThreaded.Handoff
import IoThreaded.CondTimed
import IoThreaded.TwiceTimed

/-!
# A closed client of `Io.Threaded`'s condition wait with a timeout: `threadedHandoffTimed`

`threadedHandoffTimed` (`iothreaded.zig`) makes `Io.Threaded`'s own `Io` value and runs `handoffTimed` with
it (the client of `tests/roadmap/cond-timeout`): `main` receives a value from a thread with
`Io.Condition.waitTimeout` and a timeout of a millisecond on the clock `awake`, and after `error.Timeout`
or `error.Canceled` receives again without a timeout. The producer wakes it with `signal` or `broadcast`,
before or after the timeout.

* `handoffTimed_spec`, `handoffTimed_safe`: from the program's own start memory and over its own `Io`
  value (`TwiceTimed.start`), `handoffTimed` gives 7 under every schedule and no schedule gives an error
  other than a stack overflow, **for every timeout** with `CondTimed.Ok`: none, a duration or a deadline,
  on every clock of OSK-01.
* `threadedHandoffTimed_spec`, `threadedHandoffTimed_safe`: so does the closed program.

The premises are those of `TwiceTimed.lean`, and the hypotheses hold together
(`HandoffTimedRuns.closed_safe`). The proof is `CancelHandoffCode`'s
(`Proofs/Shared/Handoff/CancelCode.lean`), as for `Handoff.lean`. 0.17.1 only: 0.16.0's condition has no
wait with a timeout.
-/

namespace IoThreaded.HandoffTimed

open Zig Zig.Conc Zig.FAssn Zig.Handoff IoThreaded.Slots IoThreaded.Futex IoThreaded.Client
open IoThreaded.Twice IoThreaded.Cond IoThreaded.Clock IoThreaded.CondTimed
open IoThreaded.TimedEvent (timedEnv threadedIo)
open IoThreaded.TwiceTimed (millisecond start)
open Zig.Handoff.CancelHandoffCode (loopOf readOf receiveOf tailOf mainOf)

variable [Os.HasEnv]

/-! ## The program -/

/-- `receiveTimed`'s generated code, with the timeout `to`. -/
noncomputable def receiver (to : Io_Timeout) : ReceiverCode ioMutex eb
    (fun p io q => ioCondTimed.waitTimeout p io q to) (fun x => !isNonErr x)
    ReceiverCode.failed .ok where
  σ := iothreaded_receiveTimedLocals
  E := iothreaded_receiveTimedExit
  stop := .br5
  rep := .rep6
  ret := .ret
  again := iothreaded_receiveTimed.again6
  after p io x := do
    match ← ((match x with
      | .error _ => do
        let e ← callRC (unwrapErr x)
        callC (Io_Mutex_unlock p io)
        pure (.ret (.error e))
      | .ok _ => pure .br7) : CM Tgt iothreaded_receiveTimedLocals iothreaded_receiveTimedExit) with
    | .br7 => pure .rep6
    | e => pure e
  after_eq _ _ x := by
    cases x
    · simp only [bind_assoc, pure_bind]; rfl
    · rfl
  body p io := iothreaded_receiveTimed.loop6 p io to
  body_eq _ _ := by
    simp only [iothreaded_receiveTimed.loop6, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br5 => readOf Io_Mutex_unlock (fun v => .ret (.ok v)) p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive p io := iothreaded_receiveTimed p io to
  receive_eq _ _ := by simp only [iothreaded_receiveTimed, receiveOf, readOf, pure_bind]; rfl

/-- `handoffTimed`'s generated code: `handoff`'s with the wait with the timeout `to`. -/
noncomputable def code (to : Io_Timeout) : CancelHandoffCode Tgt Slots.Io := { Handoff.code with
  wait := fun p io q => ioCondTimed.waitTimeout p io q to
  X := receiver to
  main := fun io all => iothreaded_handoffTimed io all to
  main_eq := ⟨iothreaded_handoffTimedLocals, iothreaded_handoffTimedExit, .ret, .br12,
    fun p io t e => match e with
      | .br12 v => tailOf Io_Event_waitUncancelable .ret p io t v
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : iothreaded_handoffTimedLocals) with b := p }, iothreaded_handoffTimedLocals.b,
    fun _ _ => by
      simp only [iothreaded_handoffTimed, mainOf, tailOf, pure_bind]
      rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ }

/-- The closed program runs on `Io.Threaded`'s `Io` value, with the timeout of a millisecond. -/
theorem program_eq (all : Bool) :
    iothreaded_threadedHandoffTimed all = iothreaded_handoffTimed threadedIo all millisecond := by
  simp only [iothreaded_threadedHandoffTimed, iothreaded_threadedOf, Io_Threaded_io, millisecond,
    threadedIo, fsym_norm, bind_pure]

/-- The closed program's timeout is one of those of the wait. -/
theorem millisecond_ok : Ok millisecond := duration_ok rfl (by decide) (by decide)

/-! ## The results -/

/-- **`main` is ready at every state of the protocol**, with the clock's state and its `Thread.current` in
its part. -/
theorem main_ready (to : Io_Timeout) (io : Slots.Io) (G : ThreadId → Gh) (m : Mem) (r : Res)
    (hr : timed (clock io) r)
    (_ : (L ((code to).lo globals0.length (timedEnv io))).part (G 0) = r) (_ : m.current = 0)
    (hi : ((code to).P globals0.length (timedEnv io) io).inv G m) : ioCondTimed.Ready 0 r m :=
  let ⟨_, _, hU⟩ := hi
  have h := sep_mono_left (P := clock io) (fun _ h => h.right) hr
  ready hU.shape.tls_main (by rwa [sep_left_comm_eq, sep_assoc_eq] at h)

section Results

variable (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
  (all : Bool)

include henv

section Every

variable {io : Slots.Io} (hE : (Mem.ofGlobals σ globals0).Knows (timedEnv io))
  (hK : (Mem.ofGlobals σ globals0).Has (clock io)) {to : Io_Timeout} (hto : Ok to)

include hE hK hto

/-- **`handoffTimed` gives 7 under every schedule** (every oracle `o`, every `fuel`), from the program's
start memory, for every timeout with `Ok`, over the `Io` value that `Io.Threaded` makes
(`TwiceTimed.start`). -/
theorem handoffTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (iothreaded_handoffTimed io all to) (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 7 :=
  (code to).run_spec io globals_fit (fun _ h => h.left) (fun _ h => h.left)
    (fun _ h => h.left) hE hK
    ((code to).waitTimeout_ok io ioCondTimed rfl (fun _ h => h) hto (main_ready to io)) all env henv h

/-- **No such run gives an error** other than a stack overflow. -/
theorem handoffTimed_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (iothreaded_handoffTimed io all to) (mem0 σ)).run ≠
      some (.error e) :=
  (code to).run_safe io globals_fit (fun _ h => h.left) (fun _ h => h.left)
    (fun _ h => h.left) hE hK
    ((code to).waitTimeout_ok io ioCondTimed rfl (fun _ h => h) hto (main_ready to io)) all env henv hne

end Every

variable (hlt : Os.HasEnv.env.ClockLt)

include hlt

/-- **`threadedHandoffTimed` gives 7 under every schedule**, from the program's start memory, whether or
not its wait times out or is canceled. -/
theorem threadedHandoffTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (iothreaded_threadedHandoffTimed all) (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨hE, hK⟩ := start hlt σ
  rw [program_eq] at h
  exact handoffTimed_spec env henv all hE hK millisecond_ok h

/-- **No run of `threadedHandoffTimed` gives an error** other than a stack overflow: no data race, no
deadlock at the kernel's futex, no illegal call through the vtable, no read of an undefined
`Thread.current`, no overflow of std's clock arithmetic, no failed assertion, no panic. -/
theorem threadedHandoffTimed_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (iothreaded_threadedHandoffTimed all) (mem0 σ)).run ≠
      some (.error e) := by
  obtain ⟨hE, hK⟩ := start hlt σ
  rw [program_eq]
  exact handoffTimed_safe env henv all hE hK millisecond_ok hne

end Results

end IoThreaded.HandoffTimed
