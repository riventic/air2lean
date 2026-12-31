import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `Io` hand-off, once for every translation and every implementation

`handoff`/`handoffAll` of `examples/sync` as a code structure (`IoHandoffCode`): the program's
generated functions with their unfolding equations over a normal form (`producerOf`, `bodyOf`,
`tailOf`, `mainOf`), and the sync objects the code calls as contracts (`MutexImpl`, `CondImpl`,
`EventImpl`). The walks (`producer_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contracts' rules (through the hand-off's
operations, `Proofs/Shared/Handoff/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the values its `main` stores into the sync
objects with their bytes) and the code equations; it proves nothing about the protocol.

The producer wakes `main` with the condition's `signal` or its `broadcast` (`wake`, `hwake`): the
hand-off's protocol has one waiter, so either gives the wake-up (`Handoff.wp_signal`,
`Handoff.wp_broadcast` from `CondImpl.signal_wp`, `CondImpl.broadcast_wp`).

The `Box`'s layout is `Io`'s (`ioLo`: `io` at 0, the mutex at 16, the condition's state and epoch
at 20 and 24, the event at 28, `v` at 32, `ready` at 36).
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Box`'s layout with an `Io` (module doc), in the block `b`, for sync objects with the
environment `env`, with the translation's `bool` encoding `eb`. Reducible, so that its `eb` is the
code's encoding for `fsym`'s rules. -/
abbrev ioLo (b : BlockId) (env : FAssn) (eb : BoolEnc) : Layout where
  b := b
  env := env
  size := 40
  align := 8
  io := 16
  mo := 16
  so := 20
  vo := 28
  xo := 32
  ro := 36
  c := 2
  c_ok := by decide
  eb := eb
  ok := by decide
  fits := by decide

namespace IoHandoffCode

variable {Tgt σ E μM μC μE : Type}

/-- The producer in normal form: under the mutex (`lock`, `unlock` at `p + 16`) `v = 7` and
`ready = true` (a `bool` of the encoding `eb`); then the condition's wake-up (`wake`, at `p + 20`)
and the event's `set` (at `p + 28`). The `io` of each call is read from the `Box`. `fin` is the
generated match on the function's exit. -/
def producerOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let pv ← callMC (ptrProject p (·.add 32))
      Zig.store (α := BitVec 32) 4 pv (7 : BitVec 32)
      let pr ← callMC (ptrProject p (·.add 36))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr true)
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (unlock pm io)
      let pc ← callMC (ptrProject p (·.add 20))
      let io ← Zig.load Io 8 p
      let _ ← callC (wake pc io)
      let pe ← callMC (ptrProject p (·.add 28))
      let io ← Zig.load Io 8 p
      let _ ← callC (set pe io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main`'s `ready` loop body in normal form: the loop-entry tick, the load of `ready` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 20` with the mutex
`p + 16`) and a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (io : Io)
    (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let pr ← callMC (ptrProject p (·.add 36))
  let r ← (letI := eb.enc; Zig.load Bool 1 pr)
  if !r then do
    let pc ← callMC (ptrProject p (·.add 20))
    let pm ← callMC (ptrProject p (·.add 16))
    let _ ← callC (wait pc io pm)
    pure rep
  else pure stop

/-- `main` after its loop's end, in normal form: the load of `v`, the mutex's `unlock`, the
event's wait, the join of the producer; the result is `v`. -/
def tailOf (unlock ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (io : Io) (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let pv ← callMC (ptrProject p (·.add 32))
  let v ← Zig.load (BitVec 32) 4 pv
  let pm ← callMC (ptrProject p (·.add 16))
  let _ ← callC (unlock pm io)
  let pe ← callMC (ptrProject p (·.add 28))
  let _ ← callC (ewait pe io)
  let _ ← joinC tid
  pure (ret (.ok v))

/-- `main` in normal form: the `Box` (a stack block; the locals `init` hold its pointer, `bOf`),
the stores of its fields (`zM`, `zC`, `zE`: the sync objects' start values), the spawn of the
producer (`sw`; its failure is the result), the mutex's `lock`, the `ready` loop, then `k`, the
generated match after the loop; the free of the `Box`, and `fin`, the match on the function's
exit. `ready` is a `bool` of the encoding `eb`. -/
def mainOf [Enc μM] [Enc μC] [Enc μE] (eb : BoolEnc) (sw : Ptr → Tgt) (zM : μM) (zC : μC)
    (zE : μE) (lock : Ptr → Io → ConcM Tgt Unit) (body : Io → Ptr → CM Tgt σ E)
    (again : E → Bool)
    (ret : Except ErrName (BitVec 32) → E) (k : Io → Ptr → ThreadId → E → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr)
    (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pm ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μM) 4 pm zM
      let pc ← callMC (ptrProject (bOf s) (·.add 20))
      Zig.store (α := μC) 4 pc zC
      let pr ← callMC (ptrProject (bOf s) (·.add 36))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr false)
      let pe ← callMC (ptrProject (bOf s) (·.add 28))
      Zig.store (α := μE) 4 pe zE
      let pv ← callMC (ptrProject (bOf s) (·.add 32))
      Zig.store (α := BitVec 32) 4 pv (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let pm ← callMC (ptrProject (bOf s) (·.add 16))
        let _ ← callC (lock pm io)
        let y ← loop (body io (bOf s)) again
        k io (bOf s) tid y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end IoHandoffCode

/-- The `Box`'s sync objects in a translation: the contracts of the functions the code calls and
the values `main` stores into the `Box`. A translation gives them once, for each of its hand-off
programs. -/
structure IoBoxObjs (Tgt : Type) where
  /-- The sync objects the code calls; the mutex's contended value is the layout's (`ioLo`). -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  Ev : EventImpl Tgt
  hM : 2 = M.c
  hC : 2 = C.c
  /-- The translation's `bool` encoding, of `ready`. -/
  eb : BoolEnc
  /-- The sync objects' start values, which `main` stores: all their bytes are 0. -/
  μM : Type
  μC : Type
  μE : Type
  [encM : Enc μM]
  [encC : Enc μC]
  [encE : Enc μE]
  zM : μM
  zC : μC
  zE : μE
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  zC_bytes : Enc.encode zC = Enc.encode (0 : BitVec 64)
  zE_bytes : Enc.encode zE = Enc.encode (0 : BitVec 32)

/-- The `Io` hand-off's code in a program's generated code (module doc). -/
structure IoHandoffCode (Tgt : Type) extends IoBoxObjs Tgt where
  /-- The producer's spawn target and its reader. -/
  sw : Ptr → Tgt
  prodOf : Tgt → Option Ptr
  hsw : ∀ p, prodOf (sw p) = some p := by intros; rfl
  /-- The producer: its locals and exit, the generated match on its exit, its wake-up. -/
  σp : Type
  [inhp : Inhabited σp]
  Ep : Type
  pret : Ep
  pfin : Ep → ConcM Tgt Unit
  pfin_ret : pfin pret = pure () := by rfl
  wake : Ptr → Io → ConcM Tgt Unit
  hwake : wake = C.signal ∨ wake = C.broadcast
  producer : Ptr → ConcM Tgt Unit
  producer_eq : ∀ p, producer p =
    IoHandoffCode.producerOf (σ := σp) eb M.lock M.unlock wake Ev.set pret pfin p
  /-- The spawn targets: the producer's target runs the producer. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, prodOf tgt = some p → dispatch tgt = (fun _ => ()) <$> producer p
  /-- `main`: its locals (with the `Box`'s pointer) and exits (the return, the loop's end, its
  repeat). -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The `ready` loop's body. -/
  body : Io → Ptr → CM Tgt σ E
  body_eq : ∀ io p, body io p = IoHandoffCode.bodyOf eb C.wait rep stop io p
  /-- The generated match after the loop: at the loop's end, the tail. -/
  k : Io → Ptr → ThreadId → E → CM Tgt σ E
  k_stop : ∀ io p tid, k io p tid stop = IoHandoffCode.tailOf M.unlock Ev.wait ret io p tid := by
    intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io =
    IoHandoffCode.mainOf eb sw zM zC zE M.lock body again ret k fin init bOf io

end Handoff
end Zig
