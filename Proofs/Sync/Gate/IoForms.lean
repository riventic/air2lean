import Proofs.Sync.Gate.Start
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `Io` gate, once for every translation and every implementation

`gatePair` of `examples/sync` as a code structure (`IoGateCode`): the program's generated
functions with their unfolding equations over a normal form (`waiterOf`, `bodyOf`, `cntOf`,
`openOf`, `mainOf`, `tailOf`), and the sync objects the code calls as contracts (`MutexImpl`,
`CondImpl`). The walks (`waiter_wp`, `open_wp`, `main_wp`) and the results (`run_spec`,
`run_safe`) are stated once, for every instance: they use only the contracts' rules (through the
gate's operations, `Proofs/Sync/Gate/Ops.lean`) and never unfold an implementation. An instance
supplies a translation's names (its spawn target, locals, exits, the values its `main` stores into
the sync objects with their bytes) and the code equations; it proves nothing about the protocol.

`main` opens the gate with the condition's `broadcast` (`wake`, `hwake`): the protocol has two
waiters, and its broadcast wakes both (`wp_broadcast` from `CondImpl.broadcast_wp`). With
`signal` the program deadlocks (the mutant `gate-broadcast-is-signal`); the structure admits only
`broadcast`.

The `Gate`'s layout is `Io`'s (`ioLo`: `io` at 0, the mutex at 16, the condition's state and
epoch at 20 and 24, `n` at 28, `open` at 32).
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Zig Zig.FAssn

namespace IoGateCode

variable {Tgt σ E : Type}

/-- A waiter's `open` loop body in normal form: the loop-entry tick, the load of `open` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 20` with the mutex
`p + 16`; its `io` read from the `Gate`) and a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let po ← callMC (ptrProject p (·.add 32))
  let o ← (letI := eb.enc; Zig.load Bool 1 po)
  if !o then do
    let pc ← callMC (ptrProject p (·.add 20))
    let io ← Zig.load Io 8 p
    let pm ← callMC (ptrProject p (·.add 16))
    let _ ← callC (wait pc io pm)
    pure rep
  else pure stop

/-- A waiter after its loop's end, in normal form: `n += 1` (at `p + 28`), the mutex's
`unlock`. -/
def cntOf (unlock : Ptr → Io → ConcM Tgt Unit) (ret : E) (p : Ptr) : CM Tgt σ E := do
  let pn ← callMC (ptrProject p (·.add 28))
  let n ← Zig.load (BitVec 32) 4 pn
  let n' ← Zig.add false n (1 : BitVec 32)
  Zig.store (α := BitVec 32) 4 pn n'
  let pm ← callMC (ptrProject p (·.add 16))
  let io ← Zig.load Io 8 p
  let _ ← callC (unlock pm io)
  pure ret

/-- A waiter in normal form: the mutex's `lock` (at `p + 16`), the `open` loop, then `k`, the
generated match after the loop; `fin`, the match on the function's exit. -/
def waiterOf [Inhabited σ] (lock : Ptr → Io → ConcM Tgt Unit) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : Ptr → E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let y ← loop (body p) again
      k p y) : CM Tgt σ E) default
  fin e

/-- `gateOpen` in normal form: under the mutex (`lock`, `unlock` at `p + 16`) `open = true` (of
the encoding `eb`); then the condition's wake-up (`wake`, at `p + 20`). The `io` of each call is
read from the `Gate`. -/
def openOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake : Ptr → Io → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (lock pm io)
      let po ← callMC (ptrProject p (·.add 32))
      (letI := eb.enc; Zig.store (α := Bool) 1 po true)
      let pm ← callMC (ptrProject p (·.add 16))
      let io ← Zig.load Io 8 p
      let _ ← callC (unlock pm io)
      let pc ← callMC (ptrProject p (·.add 20))
      let io ← Zig.load Io 8 p
      let _ ← callC (wake pc io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main` after its second spawn, in normal form: `gateOpen`, the joins of both waiters, the
load of `n`; the result is `n`. -/
def tailOf (gopen : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (t₁ t₂ : ThreadId) : CM Tgt σ E := do
  let _ ← callC (gopen p)
  let _ ← joinC t₁
  let _ ← joinC t₂
  let pn ← callMC (ptrProject p (·.add 28))
  let n ← Zig.load (BitVec 32) 4 pn
  pure (ret (.ok n))

/-- `main` in normal form: the `Gate` (a stack block; the locals `init` hold its pointer, `bOf`),
the stores of its fields (`zM`, `zC`: the sync objects' start values), the spawn of the first
waiter (its failure is the result), the second (`sw`; at its failure `gateOpen`, the join of the
first, the failure as the result; else `br`), then `k`, the generated match after it; the free
of the `Gate`, and `fin`, the match on the function's exit. `open` is a `bool` of the encoding
`eb`. -/
def mainOf [Enc μM] [Enc μC] (eb : BoolEnc) (sw : Ptr → Tgt) (zM : μM) (zC : μC)
    (gopen : Ptr → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 40 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (bOf s) io
      let pm ← callMC (ptrProject (bOf s) (·.add 16))
      Zig.store (α := μM) 4 pm zM
      let pc ← callMC (ptrProject (bOf s) (·.add 20))
      Zig.store (α := μC) 4 pc zC
      let po ← callMC (ptrProject (bOf s) (·.add 32))
      (letI := eb.enc; Zig.store (α := Bool) 1 po false)
      let pn ← callMC (ptrProject (bOf s) (·.add 28))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok t₁ => do
        let y ← (do
          let t₂ ← spawnC (sw (bOf s))
          if isNonErr t₂ then do
            let t₂' ← callRC (unwrapPayload t₂)
            pure (br t₂')
          else do
            let _ ← callRC (unwrapErr t₂)
            let n ← callRC (unwrapErr t₂)
            let _ ← callC (gopen (bOf s))
            let _ ← joinC t₁
            pure (ret (.error n)) : CM Tgt σ E)
        k (bOf s) t₁ y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end IoGateCode

/-- The `Io` gate's code in a program's generated code (module doc). -/
structure IoGateCode (Tgt : Type) where
  /-- The sync objects the code calls; the mutex's contended value is the layout's (`ioLo`). -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  hM : 2 = M.c
  hC : 2 = C.c
  /-- The translation's `bool` encoding, of `open`. -/
  eb : BoolEnc
  /-- The sync objects' start values, which `main` stores: all their bytes are 0. -/
  μM : Type
  μC : Type
  [encM : Enc μM]
  [encC : Enc μC]
  zM : μM
  zC : μC
  zM_bytes : Enc.encode zM = Enc.encode (0 : BitVec 32)
  zC_bytes : Enc.encode zC = Enc.encode (0 : BitVec 64)
  /-- The waiters' spawn target and its reader. -/
  sw : Ptr → Tgt
  kidOf : Tgt → Option Ptr
  hsw : ∀ p, kidOf (sw p) = some p := by intros; rfl
  /-- A waiter: its locals and exits (the return, the loop's end, its repeat). -/
  σw : Type
  [inhw : Inhabited σw]
  Ew : Type
  wret : Ew
  wstop : Ew
  wrep : Ew
  wagain : Ew → Bool
  wagain_rep : wagain wrep = true := by rfl
  wagain_stop : wagain wstop = false := by rfl
  wfin : Ew → ConcM Tgt Unit
  wfin_ret : wfin wret = pure () := by rfl
  /-- The `open` loop's body and the generated match after it: at the loop's end, `n += 1`. -/
  body : Ptr → CM Tgt σw Ew
  body_eq : ∀ p, body p = IoGateCode.bodyOf eb C.wait wrep wstop p
  wk : Ptr → Ew → CM Tgt σw Ew
  wk_stop : ∀ p, wk p wstop = IoGateCode.cntOf M.unlock wret p := by intros; rfl
  waiter : Ptr → ConcM Tgt Unit
  waiter_eq : ∀ p, waiter p = IoGateCode.waiterOf M.lock body wagain wk wfin p
  /-- `gateOpen`: its locals and exit; the wake-up is the condition's `broadcast`. -/
  σo : Type
  [inho : Inhabited σo]
  Eo : Type
  oret : Eo
  ofin : Eo → ConcM Tgt Unit
  ofin_ret : ofin oret = pure () := by rfl
  gopen : Ptr → ConcM Tgt Unit
  gopen_eq : ∀ p, gopen p = IoGateCode.openOf (σ := σo) eb M.lock M.unlock C.broadcast oret ofin p
  /-- The spawn targets: the waiters' target runs a waiter. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, kidOf tgt = some p → dispatch tgt = (fun _ => ()) <$> waiter p
  /-- `main`: its locals (with the `Gate`'s pointer) and exits. -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  br : ThreadId → E
  /-- The generated match after the second spawn: after it, the tail. -/
  k : Ptr → ThreadId → E → CM Tgt σ E
  k_br : ∀ p t₁ t₂, k p t₁ (br t₂) = IoGateCode.tailOf gopen ret p t₁ t₂ := by intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = IoGateCode.mainOf eb sw zM zC gopen ret br k fin init bOf io

end Gate
end Zig
