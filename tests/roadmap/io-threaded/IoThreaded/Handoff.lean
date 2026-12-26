import IoThreaded.Cond
import Proofs.Shared.Handoff.CancelCode

/-!
# A closed client of `Io.Threaded`'s cancelable condition wait: `threadedHandoff`

`threadedHandoff` (`iothreaded.zig`) makes `Io.Threaded`'s own `Io` value and runs `handoff` with it
(the client of `tests/roadmap/cond-cancel`): `main` receives a value from a thread with
`Io.Condition.wait`, and after `error.Canceled` receives again without cancelation. The producer wakes
it with `signal` or `broadcast`. That wait reaches `Io.Threaded.futexWait` through the vtable, as the
event's does in `Twice.lean`.

* `threadedHandoff_spec`, `threadedHandoff_safe`: every schedule gives 7, and none gives an error
  other than a stack overflow, from the program's own start memory. The premises are those of
  `threadedTwice`.
* `main_ready`: `main` is ready for the wait at every state of the protocol, with its
  `Thread.current` in its part (`Twice.ready`).

The proof is `CancelHandoffCode`'s (`Proofs/Shared/Handoff/CancelCode.lean`), which holds over every
`MutexImpl`, `CondCancelImpl` and `EventImpl`. This file gives the translation's names and equations;
one text for every version and OS. The versions' waits differ, so `IoThreaded.Cond` is the version's
file (`Cond0_16_0.lean`, `Cond0_17_1.lean`).
-/

namespace IoThreaded.Handoff

open Zig Zig.Conc Zig.FAssn Zig.Handoff IoThreaded.Slots IoThreaded.Futex IoThreaded.Client
open IoThreaded.Twice IoThreaded.Cond
open Zig.Handoff.CancelHandoffCode (producerOf loopOf readOf receiveOf tailOf mainOf)

variable [Os.HasEnv]

/-! ## The program -/

/-- `receive`'s generated code. -/
noncomputable def receiver : ReceiverCode ioMutex eb ioCond.waitCancelable (fun x => !isNonErr x)
    ReceiverCode.failed .ok where
  σ := iothreaded_receiveLocals
  E := iothreaded_receiveExit
  stop := .br4
  rep := .rep5
  ret := .ret
  again := iothreaded_receive.again5
  after p io x := do
    match ← ((match x with
      | .error _ => do
        let e ← callRC (unwrapErr x)
        callC (Io_Mutex_unlock p io)
        pure (.ret (.error e))
      | .ok _ => pure .br6) : CM Tgt iothreaded_receiveLocals iothreaded_receiveExit) with
    | .br6 => pure .rep5
    | e => pure e
  after_eq _ _ x := by
    cases x
    · simp only [bind_assoc, pure_bind]; rfl
    · rfl
  body := iothreaded_receive.loop5
  body_eq _ _ := by
    simp only [iothreaded_receive.loop5, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br4 => readOf Io_Mutex_unlock (fun v => .ret (.ok v)) p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive := iothreaded_receive
  receive_eq _ _ := by simp only [iothreaded_receive, receiveOf, readOf, pure_bind]; rfl

/-- `receiveUncancelable`'s generated code. -/
noncomputable def receiverU : ReceiverCode ioMutex eb ioCond.wait (fun _ => false) (fun _ => 0)
    fun v => v where
  σ := iothreaded_receiveUncancelableLocals
  E := iothreaded_receiveUncancelableExit
  stop := .br4
  rep := .rep5
  ret := .ret
  again := iothreaded_receiveUncancelable.again5
  after _ _ _ := pure .rep5
  after_eq _ _ _ := rfl
  body := iothreaded_receiveUncancelable.loop5
  body_eq _ _ := by
    simp only [iothreaded_receiveUncancelable.loop5, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br4 => readOf Io_Mutex_unlock .ret p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive := iothreaded_receiveUncancelable
  receive_eq _ _ := by
    simp only [iothreaded_receiveUncancelable, receiveOf, readOf, pure_bind]; rfl

/-- `handoff`'s generated code (`CancelHandoffCode`). Its producer has an instance of
`Io.Threaded.Thread.current`. -/
noncomputable def code : CancelHandoffCode Tgt Slots.Io where
  M := ioMutex
  C := ioCond.toCondImpl
  Ev := ioEvent
  wait := ioCond.waitCancelable
  eb := eb
  producer := iothreaded_producer
  producer_eq := ⟨iothreaded_producerLocals, iothreaded_producerExit, inferInstance, .ret, _,
    fun _ _ _ => by
      simp only [iothreaded_producer, producerOf, bind_assoc, pure_bind, Norm.ite_bind]
      rfl, rfl⟩
  X := receiver
  XU := receiverU
  sw := Tgt.iothreaded_producer
  argOf
    | .iothreaded_producer a => some a
    | _ => none
  tls := tlsInit
  tls_ok := by decide +kernel
  dispatch := dispatch
  dispatch_eq
    | .iothreaded_producer _, _, h => by cases h; rfl
    | .iothreaded_work _, _, h | .iothreaded_add _, _, h => nomatch h
  β := iothreaded_Parcel
  z := { m := { state := { raw := .unlocked } },
         c := { state := { raw := Packed.ofBits 0#32 }, epoch := { raw := 0#32 } },
         done := .unset, v := 0#32, ready := false }
  z_bytes := by decide +kernel
  main := iothreaded_handoff
  main_eq := ⟨iothreaded_handoffLocals, iothreaded_handoffExit, .ret, .br11,
    fun p io t e => match e with
      | .br11 v => tailOf Io_Event_waitUncancelable .ret p io t v
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : iothreaded_handoffLocals) with b := p }, iothreaded_handoffLocals.b,
    fun _ _ => by
      simp only [iothreaded_handoff, mainOf, tailOf, pure_bind]
      rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The results -/

/-- **`main` is ready at every state of the protocol**, with its `Thread.current` in its part. -/
theorem main_ready (io : Slots.Io) (G : ThreadId → Gh) (m : Mem) (r : Res)
    (hr : timed (idleCell 0) r)
    (_ : (L (code.lo globals0.length (slotsEnv io))).part (G 0) = r) (_ : m.current = 0)
    (hi : (code.P globals0.length (slotsEnv io) io).inv G m) : ioCond.Ready 0 r m :=
  let ⟨_, _, hU⟩ := hi
  ready hU.shape.tls_main hr

section Results

variable (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
  (all : Bool)

include henv

/-- **`threadedHandoff` gives 7 under every schedule** (every oracle `o`, every `fuel`), from the
program's start memory. No request is ever pending at `main`, which `Io.Threaded` did not start
(`IoFutexImpl.Pending`). -/
theorem threadedHandoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (iothreaded_threadedHandoff all) (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨io, -, he, hE⟩ := Twice.env_start σ
  rw [he] at h
  exact code.run_spec io globals_fit (fun _ h => h.left) (fun _ h => h.left) (fun _ h => h.left) hE
    (current_start σ)
    (code.waitCancel_ok io ioCond rfl (fun _ h => h) (fun _ => timed_plain) (main_ready io)) all env henv h

/-- **No run of `threadedHandoff` gives an error** other than a stack overflow: no data race, no
deadlock at the kernel's futex, no illegal call through the vtable, no read of an undefined
`Thread.current`, no panic. -/
theorem threadedHandoff_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (iothreaded_threadedHandoff all) (mem0 σ)).run ≠
      some (.error e) := by
  obtain ⟨io, -, he, hE⟩ := Twice.env_start σ
  rw [he]
  exact code.run_safe io globals_fit (fun _ h => h.left) (fun _ h => h.left) (fun _ h => h.left) hE
    (current_start σ)
    (code.waitCancel_ok io ioCond rfl (fun _ h => h) (fun _ => timed_plain) (main_ready io)) all env henv hne

end Results

end IoThreaded.Handoff
