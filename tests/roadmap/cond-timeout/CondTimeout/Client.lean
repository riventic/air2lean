import CondTimeout.Spec
import Proofs.Shared.Handoff.CancelCode

/-!
# A client of std's `Io.Condition.waitTimeout`, for every `std.Io` and every timeout

`handoff` of `cond_timeout.zig`: `main` spawns a producer and receives its value. `receive` waits with
std's `waitTimeout` and returns `error.Timeout` or `error.Canceled` when that wait did; `main` then
receives again without a timeout. `receive_wp`: what `receive` returns, and that `error.Timeout` comes
only when the clock was at or past the deadline (`TExpired`). `handoff_spec`: the result is 7 under
every schedule. `handoff_safe`: no schedule gives an error (no race, no deadlock, no illegal call, no
panic, no overflow in std's clock arithmetic).

They hold for **every implementation `F` of the futex contract** with the wait with a timeout
next to a lock (`IoFutexImpl.TimedWord`, at the deadlines of `WaitOk`) that is ready for `main`'s
waits (`ReadyMain`), **every clock** with a range `V` and a state `R` of its own, every `Io` whose
vtable meets both, and every timeout with `TOk V`. The clock's state is a resource of the program's
globals (`Mem.Has`); `main` owns it from its start to its end, also while it is registered at the
condition, so only `main` can wait with a timeout. Which implementations are ready today: `docs/interfaces.md`.

The proof is `CancelHandoffCode`'s (`Proofs/Shared/Handoff/CancelCode.lean`), which uses the contracts of
the sync objects only. This file gives the translation's names and equations, and the contracts'
instances of `Spec.lean`.
-/

namespace CondTimeout.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondTimeout CondTimeout.Spec
open Zig.Handoff.CancelHandoffCode (producerOf loopOf readOf receiveOf tailOf mainOf)

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) {OkW : Io_Timeout → Prop}
  {V : IoClocks Io_Clock} {R : FAssn}
  (hFt : ∀ v, F.TimedWord Io_Timeout (fun to => to ≠ .none) OkW (clock V R v))
  (hokW : WaitOk V OkW) (io : CondTimeout.Io) (b : BlockId)

/-- The translation's `bool`, of `ready`. -/
abbrev eb : BoolEnc := ⟨inferInstance, rfl⟩

/-! ## The program -/

/-- `receive`'s generated code, with the timeout `to`. -/
def receiver (to : Io_Timeout) : ReceiverCode (ioMutex F) eb
    (fun p io q => (ioCond F hFc hFt hokW).waitTimeout p io q to) (fun x => !isNonErr x)
    ReceiverCode.failed .ok where
  σ := receiveLocals
  E := receiveExit
  stop := .br5
  rep := .rep6
  ret := .ret
  again := receive.again6
  after p io x := do
    match ← ((match x with
      | .error _ => do
        let e ← callRC (unwrapErr x)
        callC (Io_Mutex_unlock p io)
        pure (.ret (.error e))
      | .ok _ => pure .br7) : CM Tgt receiveLocals receiveExit) with
    | .br7 => pure .rep6
    | e => pure e
  after_eq _ _ x := by
    cases x
    · simp only [bind_assoc, pure_bind]; rfl
    · rfl
  body p io := receive.loop6 p io to
  body_eq _ _ := by
    simp only [receive.loop6, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br5 => readOf Io_Mutex_unlock (fun v => .ret (.ok v)) p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive p io := receive p io to
  receive_eq _ _ := by simp only [receive, receiveOf, readOf, pure_bind]; rfl

/-- `receiveUncancelable`'s generated code. -/
def receiverU : ReceiverCode (ioMutex F) eb (ioCondU F).wait (fun _ => false) (fun _ => 0)
    fun v => v where
  σ := receiveUncancelableLocals
  E := receiveUncancelableExit
  stop := .br4
  rep := .rep5
  ret := .ret
  again := receiveUncancelable.again5
  after _ _ _ := pure .rep5
  after_eq _ _ _ := rfl
  body := receiveUncancelable.loop5
  body_eq _ _ := by
    simp only [receiveUncancelable.loop5, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br4 => readOf Io_Mutex_unlock .ret p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive := receiveUncancelable
  receive_eq _ _ := by simp only [receiveUncancelable, receiveOf, readOf, pure_bind]; rfl

/-- `handoff`'s generated code (`CancelHandoffCode`), with the timeout `to`. -/
def code (to : Io_Timeout) : CancelHandoffCode Tgt CondTimeout.Io where
  M := ioMutex F
  C := ioCondU F
  Ev := ioEvent F
  wait p io q := (ioCond F hFc hFt hokW).waitTimeout p io q to
  eb := eb
  producer := producer
  producer_eq := ⟨producerLocals, producerExit, inferInstance, .ret, _, fun _ _ _ => by
    simp only [producer, producerOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩
  X := receiver F hFc hFt hokW to
  XU := receiverU F
  sw := Tgt.producer
  argOf
    | .producer a => some a
  dispatch := dispatch
  dispatch_eq
    | .producer _, _, h => by cases h; rfl
  β := Box
  z := { m := { state := { raw := .unlocked } },
         c := { state := { raw := Packed.ofBits 0#32 }, epoch := { raw := 0#32 } },
         done := .unset, v := 0#32, ready := false }
  z_bytes := by decide +kernel
  main io all := handoff io all to
  main_eq := ⟨handoffLocals, handoffExit, .ret, .br12,
    fun p io t e => match e with
      | .br12 v => tailOf Io_Event_waitUncancelable .ret p io t v
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : handoffLocals) with b := p }, handoffLocals.b,
    fun _ _ => by
      simp only [handoff, mainOf, tailOf, pure_bind]
      rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The protocol -/

/-- The `Box`'s layout (that of the `std.Thread` hand-off, with `Io.Mutex`'s contended value 2). -/
abbrev lo : Layout := threadLo b (timedEnv F hFt io) 2 (.inr (.inl rfl)) eb

/-- The client's protocol. Its producer's argument is a target's that captured `main`'s `io`. -/
noncomputable abbrev P : Proto Tgt Gh :=
  proto (lo F hFt io b) (argProd (fun | .producer a => some a) io)

/-- `F` is ready for a wait of `main` that a request can end, with the clock's state and the plain mode
as `main`'s part, at every state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyMain : Prop :=
  ∀ r, timed (clock V R io) r → F.ReadyAt (L (lo F hFt io b)) (P F hFt io b) 0 r

/-- `main` is out of the mutex, at `run`. -/
def Out (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM, timed (clock V R io) rM ∧
    (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m

include hFc hokW in
/-- **`receive`** with the timeout `to`: the producer's 7, `error.Canceled`, or `error.Timeout` when the
clock was at or past the deadline. `main` is out of the mutex and of the condition, so it can wait
again. -/
theorem receive_wp {p : Ptr} (hp : p = (lo F hFt io b).st.ptr) {to : Io_Timeout} (hto : TOk V to)
    (hrdy : ReadyMain F hFt io b) {rM : Res} (hK : timed (clock V R io) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F hFt io b).WP 0 (receive p io to) (fun r G' m' _ =>
      (r = .ok 7 ∨ r = .error "Canceled" ∨ r = .error "Timeout" ∧ TExpired V to) ∧
       Out F hFt io b G' m') G m d := by
  subst hp
  refine WP.mono ?_ ((code F hFc hFt hokW to).receive_wp (b := b) io (fun _ h => h.left)
    (fun _ => timed_plain)
    ((code F hFc hFt hokW to).waitTimeout_ok io (ioCond F hFc hFt hokW) rfl (fun _ h => h) hto
      fun G m r hr => hrdy r hr G m) hK hi)
  rintro _ _ _ _ ⟨hr, h⟩
  exact ⟨hr.imp_right fun ⟨_, h, he⟩ => by subst h; simpa using he, h⟩

/-! ## The results, for every `Io` -/

section Results

variable {F hFt} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (timedEnv F hFt io))
  (hK : (Mem.ofGlobals σ₀ gs).Has (clock V R io)) (hrdy : ReadyMain F hFt io gs.length)
  (all : Bool) {to : Io_Timeout} (hto : TOk V to)

include hFc hokW henv hfit hE hK hrdy hto

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s wait times out or is
canceled. -/
theorem handoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff io all to) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 :=
  (code F hFc hFt hokW to).run_spec io hfit (fun _ h => h.left) (fun _ h => h.left)
    (fun _ h => h.left) hE hK
    ((code F hFc hFt hokW to).waitTimeout_ok io (ioCond F hFc hFt hokW) rfl (fun _ h => h) hto
      fun G m r hr => hrdy r hr G m) all env henv h

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no illegal call, no
overflow. -/
theorem handoff_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff io all to) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  (code F hFc hFt hokW to).run_safe io hfit (fun _ h => h.left) (fun _ h => h.left)
    (fun _ h => h.left) hE hK
    ((code F hFc hFt hokW to).waitTimeout_ok io (ioCond F hFc hFt hokW) rfl (fun _ h => h) hto
      fun G m r hr => hrdy r hr G m) all env henv he

end Results

end CondTimeout.Client
