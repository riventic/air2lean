import Proofs.Shared.Handoff.ThreadForms
import Proofs.Shared.Handoff.Ops

/-!
# The code of the hand-off with a wait that can end with an error (`CancelHandoffCode`)

The names of a translation with their equations over the normal forms `producerOf`, `receiveOf` and `mainOf`, and the
sync objects as their contracts. The receivers (`ReceiverCode`) take the condition wait that they call as a parameter;
`wp_wait` says what they need of it. The walks are in `Proofs/Shared/Handoff/CancelCode.lean`; the invariant of a
receiver's `ready` loop is generated from this file (`Proofs/Shared/Handoff/CancelInv.lean`).
-/

namespace Zig.Handoff

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

/-! ## The normal forms -/

namespace CancelHandoffCode

variable {Tgt ι σ E β ω R : Type}

/-- The producer: under the mutex `v = 7` and `ready = true`; then the condition's `broadcast` when
`all`, else its `signal`, and the event's `set`. -/
def producerOf [Inhabited σ] (eb : BoolEnc)
    (lock unlock signal broadcast set : Ptr → ι → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) (all : Bool) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 16))
      Zig.store (α := BitVec 32) 4 q (7 : BitVec 32)
      let q ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 q true)
      callC (unlock p io)
      if all then do
        let q ← callMC (ptrProject p (·.add 4))
        callC (broadcast q io)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        pure ret
      else do
        let q ← callMC (ptrProject p (·.add 4))
        callC (signal q io)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        pure ret) : CM Tgt σ E) default
  fin e

/-- The body of a receiver's `ready` loop: the load of `ready`; at `false` the wait `wait`, and the
code `after` with its result, else the loop's end. -/
def loopOf (eb : BoolEnc) (wait : Ptr → ι → Ptr → ConcM Tgt ω) (after : Ptr → ι → ω → CM Tgt σ E)
    (stop : E) (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  let q ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 q)
  if !r then do
    let q ← callMC (ptrProject p (·.add 4))
    let x ← callC (wait q io p)
    after p io x
  else pure stop

/-- A receiver after its loop's end: the load of `v` and the mutex's `unlock`. -/
def readOf (unlock : Ptr → ι → ConcM Tgt Unit) (ret : BitVec 32 → E) (p : Ptr) (io : ι) :
    CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 q
  callC (unlock p io)
  pure (ret v)

/-- A receiver: the mutex's `lock`, its loop, and the generated match `k` after it. -/
def receiveOf [Inhabited σ] (lock : Ptr → ι → ConcM Tgt Unit) (body : Ptr → ι → CM Tgt σ E)
    (again : E → Bool) (k : Ptr → ι → E → CM Tgt σ E) (fin : E → ConcM Tgt R) (p : Ptr) (io : ι) :
    ConcM Tgt R := do
  let e ← StateT.run' (do
      callC (lock p io)
      let e ← loop (body p io) again
      k p io e) default
  fin e

/-- `main` after it has the value: the event's wait and the join of the producer. -/
def tailOf (ewait : Ptr → ι → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (io : ι) (t : ThreadId) (v : BitVec 32) : CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 12))
  callC (ewait q io)
  let _ ← joinC t
  pure (ret (.ok v))

/-- `main`: the `Box`, the spawn of the producer, the receiver `receive`, after its error the receiver
`receiveU`, and the end. The match on the value's block is `k`. -/
def mainOf [Enc β] (z : β) (sw : Ptr × ι × Bool → Tgt)
    (receive : Ptr → ι → ConcM Tgt (Except ErrName (BitVec 32)))
    (receiveU : Ptr → ι → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E)
    (br : BitVec 32 → E) (k : Ptr → ι → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) (io : ι)
    (all : Bool) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := β) 4 (bOf s) z
      let r ← spawnC (sw (bOf s, io, all))
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let e ← (do
          let x ← callC (receive (bOf s) io)
          if isNonErr x then do
            let v ← callRC (unwrapPayload x)
            pure (br v)
          else do
            let _ ← callRC (unwrapErr x)
            let v ← callC (receiveU (bOf s) io)
            pure (br v))
        k (bOf s) io t e) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end CancelHandoffCode

open CancelHandoffCode

/-- A receiver in a program's generated code, over the mutex `M` and the condition wait `wait`: after
a result `x` with `leave x` it unlocks and returns `out x`, else it repeats its loop; at the loop's
end it returns `val v`. -/
structure ReceiverCode {Tgt ι ω R : Type} (M : MutexImpl Tgt ι) (eb : BoolEnc)
    (wait : Ptr → ι → Ptr → ConcM Tgt ω) (leave : ω → Bool) (out : ω → R) (val : BitVec 32 → R) where
  /-- The mutex's contended value fits the `Box`'s layout. -/
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3 := by
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  σ : Type
  [inh : Inhabited σ]
  E : Type
  stop : E
  rep : E
  ret : R → E
  again : E → Bool
  again_stop : again stop = false := by rfl
  again_rep : again rep = true := by rfl
  again_ret : ∀ r, again (ret r) = false := by intros; rfl
  after : Ptr → ι → ω → CM Tgt σ E
  after_eq : ∀ p io x, after p io x =
    if leave x then (do callC (M.unlock p io); pure (ret (out x))) else pure rep
  body : Ptr → ι → CM Tgt σ E
  body_eq : ∀ p io, body p io = loopOf eb wait after stop p io
  k : Ptr → ι → E → CM Tgt σ E
  k_stop : ∀ p io, k p io stop = readOf M.unlock (fun v => ret (val v)) p io := by intros; rfl
  k_ret : ∀ p io r, k p io (ret r) = pure (ret r) := by intros; rfl
  fin : E → ConcM Tgt R
  fin_ret : ∀ r, fin (ret r) = pure r := by intros; rfl
  receive : Ptr → ι → ConcM Tgt R
  receive_eq : ∀ p io, receive p io = receiveOf M.lock body again k fin p io

attribute [instance] ReceiverCode.inh

/-- The result of a receiver whose wait ended with an error: that error. -/
def ReceiverCode.failed : Except ErrName Unit → Except ErrName (BitVec 32)
  | .error n => .error n
  | .ok _ => .ok 0

/-- `handoff` in a program's generated code (module doc). -/
structure CancelHandoffCode (Tgt ι : Type) where
  /-- The mutex, the condition and the event the code calls. -/
  M : MutexImpl Tgt ι
  C : CondImpl Tgt ι
  hC : M.c = C.c := by rfl
  Ev : EventImpl Tgt ι
  /-- The wait of `receive`, which can end with an error. -/
  wait : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  /-- The translation's `bool`, of `ready`. -/
  eb : BoolEnc
  producer : Ptr → ι → Bool → ConcM Tgt Unit
  producer_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io all, producer p io all =
      producerOf (σ := σ) eb M.lock M.unlock C.signal C.broadcast Ev.set ret fin p io all) ∧
    fin ret = pure ()
  /-- The receivers: with that wait, and with the condition's own. -/
  X : ReceiverCode M eb wait (fun x => !isNonErr x) ReceiverCode.failed .ok
  XU : ReceiverCode M eb C.wait (fun _ => false) (fun _ => 0) fun v => v
  /-- The producer's spawn target and its inverse. -/
  sw : Ptr × ι × Bool → Tgt
  argOf : Tgt → Option (Ptr × ι × Bool)
  hsw : ∀ a, argOf (sw a) = some a := by intros; rfl
  /-- The program's `threadlocal` globals (`tlsInit`): the producer makes and frees its instances. -/
  tls : List (BlockId × Array Byte × Nat) := []
  tls_ok : ∀ x ∈ tls, 0 < x.2.2 ∧ 0 < x.2.1.size := by nofun
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt a, argOf tgt = some a →
    dispatch tgt = ConcM.withTls tls ((fun _ => ()) <$> producer a.1 a.2.1 a.2.2)
  /-- The `Box`'s start value, which `main` stores. -/
  β : Type
  [enc : Enc β]
  z : β
  z_bytes : Enc.encode z = ThreadHandoffCode.box0 eb
  main : ι → Bool → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : BitVec 32 → E)
      (k : Ptr → ι → ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr),
    (∀ io all, main io all =
      mainOf (σ := σ) z sw X.receive XU.receive ret br k fin init bOf io all) ∧
      (∀ p io t v, k p io t (br v) = tailOf Ev.wait ret p io t v) ∧
      (∀ v, fin (ret v) = pure v) ∧ ∀ p, bOf (init p) = p

/-- **The step of a wait that is a parameter** (`ReceiverCode`), with `main`'s part in `T`: `main`, which holds the mutex
and read `ready = false`, holds it again, with a result in `W`. It is the wait's obligation `hw` as a rule of the
protocol, for every operation `wait`; `CancelHandoffCode.waitCancel_ok` is that obligation for the cancelable wait of every
`CondCancelImpl`, `CancelHandoffCode.waitTimeout_ok` for the wait with a timeout of every `CondTimedImpl`. -/
theorem wp_wait {Lo : Layout} {Tgt ι ω : Type} {prodOf : Tgt → Option Ptr} {wait : Ptr → ι → Ptr → ConcM Tgt ω}
    {io : ι} {T : FAssn} {W : ω → Prop}
    (hw : ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}, T rM →
      (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m → m.current = 0 →
      (G 1).2.ph.hasR = false →
      (proto Lo prodOf).WP 0 (wait (Lo.st.ptr.add 4) io Lo.st.ptr) (fun x G' m' d' =>
        d' < d ∧ m'.current = 0 ∧ W x ∧ ∃ rM' rL', T rM' ∧
          (proto Lo prodOf).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d)
    {p q : Ptr} (hp : p = Lo.st.ptr.add 4) (hq : q = Lo.st.ptr)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hT : T rM)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (proto Lo prodOf).WP 0 (wait p io q) (fun x G' m' d' => d' < d ∧ m'.current = 0 ∧ W x ∧
      ∃ rM' rL', T rM' ∧ (proto Lo prodOf).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d := by
  subst hp hq
  exact hw hT hi hc hr

end Zig.Handoff
