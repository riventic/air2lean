import CondCancel.ReceiveSpec
import Proofs.Shared.Handoff.CancelCode

/-!
# A client of std's cancelable condition wait, for every `std.Io`

`handoff` of `receive.zig`: `main` spawns a producer and receives its value. `receive` waits with
std's cancelable `Io.Condition.wait` and returns `error.Canceled` when that wait was canceled;
`main` then receives again without cancelation. `handoff_spec`: the result is 7 under every
schedule. `handoff_safe`: no schedule gives an error (no race, no deadlock, no illegal call, no
panic). Both hold for **every implementation `F` of the futex contract** with a cancelable wait next
to a lock (`IoFutexImpl.CancelWord`) that is ready for such a wait of `main` (`ReadyMain`), every
`Io` whose vtable meets it, and a producer that signals or broadcasts. Which implementations are
ready today: `docs/interfaces.md`.

The proof is `CancelHandoffCode`'s (`Proofs/Shared/Handoff/CancelCode.lean`), which holds over every
translation and every implementation of the sync objects' contracts. This file gives the
translation's names and equations, and the contracts' instances of `ReceiveSpec.lean`. `main` keeps
no resource of the globals here (`R := emp`), and the program has no `threadlocal` global.
-/

namespace CondCancel.ReceiveClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondCancel.Receive CondCancel.ReceiveSpec
open Zig.Handoff.CancelHandoffCode (producerOf loopOf readOf receiveOf tailOf mainOf)

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) (io : Receive.Io) (b : BlockId)

/-- The translation's `bool`, of `ready`. -/
abbrev eb : BoolEnc := ⟨inferInstance, rfl⟩

/-! ## The program -/

/-- `receive`'s generated code. -/
def receiver : ReceiverCode (ioMutex F) eb (ioCond F hFc).waitCancelable (fun x => !isNonErr x)
    ReceiverCode.failed .ok where
  σ := receiveLocals
  E := receiveExit
  stop := .br4
  rep := .rep5
  ret := .ret
  again := receive.again5
  after p io x := do
    match ← ((match x with
      | .error _ => do
        let e ← callRC (unwrapErr x)
        callC (Io_Mutex_unlock p io)
        pure (.ret (.error e))
      | .ok _ => pure .br6) : CM Tgt receiveLocals receiveExit) with
    | .br6 => pure .rep5
    | e => pure e
  after_eq _ _ x := by
    cases x
    · simp only [bind_assoc, pure_bind]; rfl
    · rfl
  body := receive.loop5
  body_eq _ _ := by
    simp only [receive.loop5, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br4 => readOf Io_Mutex_unlock (fun v => .ret (.ok v)) p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive := receive
  receive_eq _ _ := by simp only [receive, receiveOf, readOf, pure_bind]; rfl

/-- `receiveUncancelable`'s generated code. -/
def receiverU : ReceiverCode (ioMutex F) eb (ioCond F hFc).wait (fun _ => false) (fun _ => 0)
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

/-- `handoff`'s generated code (`CancelHandoffCode`). -/
def code : CancelHandoffCode Tgt Receive.Io where
  M := ioMutex F
  C := (ioCond F hFc).toCondImpl
  Ev := ioEvent F
  wait := (ioCond F hFc).waitCancelable
  eb := eb
  producer := producer
  producer_eq := ⟨producerLocals, producerExit, inferInstance, .ret, _, fun _ _ _ => by
    simp only [producer, producerOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩
  X := receiver F hFc
  XU := receiverU F hFc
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
  main := handoff
  main_eq := ⟨handoffLocals, handoffExit, .ret, .br11,
    fun p io t e => match e with
      | .br11 v => tailOf Io_Event_waitUncancelable .ret p io t v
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
abbrev lo : Layout := threadLo b (cancelEnv F io) 2 (.inr (.inl rfl)) eb

/-- The producer's argument, for a target that captured `main`'s `io`. -/
noncomputable abbrev prodOf : Tgt → Option Ptr :=
  argProd (fun | .producer a => some a) io

/-- The client's protocol. -/
noncomputable abbrev P : Proto Tgt Gh := proto (lo F io b) (prodOf io)

/-- `F` is ready for a cancelable wait of `main`, whose part is the `Box`'s padding in the plain mode
(`inv_of_box`), at every state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyMain : Prop := ∀ r : Res, r.Plain → F.ReadyAt (L (lo F io b)) (P F io b) 0 r

include hFc in
/-- **`receive`**: the producer's 7, or `error.Canceled`; `main` is out of the mutex and of the
condition, so it can wait again. -/
theorem receive_wp {p : Ptr} (hp : p = (lo F io b).st.ptr) {rM : Res} (hpl : rM.Plain)
    (hrdy : ReadyMain F io b) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F io b).WP 0 (receive p io) (fun r G' m' _ =>
      (r = .ok 7 ∨ r = .error "Canceled") ∧ m'.current = 0 ∧
      (P F io b).inv (upd G' 0 (gO rM { ph := .run })) m') G m d := by
  subst hp
  refine WP.mono ?_ ((code F hFc).receive_wp (b := b) io (fun _ h => h.left) (T := (· = rM))
    (fun _ h => h ▸ hpl)
    ((code F hFc).waitCancel_ok (T := (· = rM)) io (ioCond F hFc) rfl (fun _ h => h)
      (fun _ h => h ▸ hpl) fun G m r hr => hrdy r (hr ▸ hpl) G m) rfl hi)
  rintro _ _ _ _ ⟨hr, hc, _, rfl, hi'⟩
  exact ⟨hr.imp_right fun ⟨_, h, he⟩ => h.trans (by simpa using he), hc, hi'⟩

/-! ## The results, for every `Io` -/

section Results

variable {F} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (cancelEnv F io)) (hrdy : ReadyMain F io gs.length)
  (all : Bool)

include hFc henv hfit hE hrdy

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s waits are canceled. -/
theorem handoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff io all) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 :=
  (code F hFc).run_spec io hfit (fun _ h => h.left) (fun _ h => h.left) (fun _ h => h.left)
    hE (.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ₀ gs).1))
    ((code F hFc).waitCancel_ok io (ioCond F hFc) rfl (fun _ h => h) (fun _ => timed_plain)
      fun G m r hr => hrdy r (timed_plain hr) G m) all env henv h

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no illegal call. -/
theorem handoff_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff io all) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (code F hFc).run_safe io hfit (fun _ h => h.left) (fun _ h => h.left) (fun _ h => h.left)
    hE (.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ₀ gs).1))
    ((code F hFc).waitCancel_ok io (ioCond F hFc) rfl (fun _ h => h) (fun _ => timed_plain)
      fun G m r hr => hrdy r (timed_plain hr) G m) all env henv he

end Results

end CondCancel.ReceiveClient
