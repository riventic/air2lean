import Proofs.Shared.Late.Ops
import ZigLean.Sep.Sync.ForkJoinFirst

/-!
# The client `late`, once for every translation and every implementation

`late` (`tests/roadmap/cond-late/cond_late.zig`) uses a mutex and a condition that start after a join:
`main` spawns a helper that gives the first value and joins it, and stores the `Box` only then. A
bystander may sleep at an event of the `Box` while `main` and a producer use the condition. `LateCode` is
the generated code: a translation's names with their equations over the normal forms (`byOf`, `prodOf`,
`bodyOf`, `mainOf`), and the sync objects as their contracts (`MutexImpl`, `CondImpl`, `EventImpl`).
`run_spec` and `run_safe` are stated once: the result is 7 under every schedule, and no schedule gives an
error.

**Two protocols.** Until the join there is no `Box`, so no lock and no condition: the first phase is
`ForkJoin.first` with the helper's contract (`Seed`), and what `main` runs after the join is walked
under the protocol of the lock and the condition (`Late.proto`), which starts at `main`'s stores
(`inv_of_box`). `phased` is the protocol of the whole program.
-/

namespace Zig.Late

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Zig.Handoff (Layout timed timed_plain)

/-! ## The normal forms -/

section Forms

variable {Tgt ι σ E μM μC μE : Type}

/-- The bystander: it waits on the event. -/
def byOf [Inhabited σ] (ewait : Ptr → ι → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let q ← callMC (ptrProject p (·.add 12))
      callC (ewait q io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- The producer: under the mutex it adds 4 to `v` and stores `ready`; then it signals. -/
def prodOf [Inhabited σ] (eb : BoolEnc) (lock unlock signal : Ptr → ι → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      callC (lock p io)
      let q ← callMC (ptrProject p (·.add 16))
      let v ← Zig.load (BitVec 32) 4 q
      let v ← Zig.add false v (4 : BitVec 32)
      Zig.store (α := BitVec 32) 4 q v
      let q ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 q true)
      callC (unlock p io)
      let q ← callMC (ptrProject p (·.add 4))
      callC (signal q io)
      pure ret) : CM Tgt σ E) default
  fin e

/-- The body of `main`'s loop: while `ready` is false, the condition's wait. -/
def bodyOf (eb : BoolEnc) (wait : Ptr → ι → Ptr → ConcM Tgt Unit) (rep stop : E) (io : ι)
    (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let q ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 q)
  if !r then do
    let q ← callMC (ptrProject p (·.add 4))
    callC (wait q io p)
    pure rep
  else pure stop

/-- `main` after its loop: it reads `v`, sets the event and joins the bystander `t` and the producer
`u`. -/
def tailOf (unlock set : Ptr → ι → ConcM Tgt Unit) (ret : Except ErrName (BitVec 32) → E) (p : Ptr)
    (io : ι) (t u : ThreadId) : CM Tgt σ E := do
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 q
  callC (unlock p io)
  let q ← callMC (ptrProject p (·.add 12))
  callC (set q io)
  let _ ← joinC t
  let _ ← joinC u
  pure (ret (.ok v))

/-- `main` after its join of the helper: it stores the `Box`, whose `v` is the seed's value, and spawns
the bystander and the producer. The match on the exit of the second spawn's block is `k`. -/
def restOf [Enc μM] [Enc μC] [Enc μE] (eb : BoolEnc) (zM : μM) (zC : μC) (zE : μE)
    (swB swP : Ptr × ι → Tgt) (set : Ptr → ι → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E)
    (k : Ptr → ι → ThreadId → E → CM Tgt σ E) (bOf : σ → Ptr) (io : ι) (s : Ptr) : CM Tgt σ E := do
  let p ← pure (bOf (← get))
  let q ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 s
  Zig.store (α := BitVec 32) 4 q v
  Zig.store (α := μM) 4 p zM
  let q ← callMC (ptrProject p (·.add 4))
  Zig.store (α := μC) 4 q zC
  let q ← callMC (ptrProject p (·.add 12))
  Zig.store (α := μE) 4 q zE
  let q ← callMC (ptrProject p (·.add 20))
  (letI := eb.enc; Zig.store (α := Bool) 1 q false)
  let r ← spawnC (swB (p, io))
  match r with
  | .error _ => do
    let n ← callRC (unwrapErr r)
    pure (ret (.error n))
  | .ok t => do
    let e ← (do
      let r ← spawnC (swP (p, io))
      if isNonErr r then do
        let u ← callRC (unwrapPayload r)
        pure (br u)
      else do
        let _ ← callRC (unwrapErr r)
        let n ← callRC (unwrapErr r)
        let q ← callMC (ptrProject p (·.add 12))
        callC (set q io)
        let _ ← joinC t
        pure (ret (.error n)))
    k p io t e

/-- `main`: the helper's spawn and join, then `rest`. -/
def mainOf (swH : Ptr → Tgt) (ret : Except ErrName (BitVec 32) → E) (rest : Ptr → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → σ) (sOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let s2 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← pure (sOf (← get))
      Zig.store (α := BitVec 32) 4 s (0 : BitVec 32)
      let r ← spawnC (swH s)
      match r with
      | .error _ => do
        let n ← callRC (unwrapErr r)
        pure (ret (.error n))
      | .ok t => do
        let _ ← joinC t
        rest s) : CM Tgt σ E) (init s1 s2)
  Zig.free s2
  Zig.free s1
  fin e

end Forms

/-- `late` in a program's generated code (module doc). -/
structure LateCode (Tgt ι : Type) where
  /-- The mutex, the condition and the event the code calls. -/
  M : MutexImpl Tgt ι
  hM : M.c = 2 := by rfl
  C : CondImpl Tgt ι
  hC : C.c = 2 := by rfl
  Ev : EventImpl Tgt ι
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
  /-- The spawn targets and their inverse: the helper's has the seed's pointer; the bystander's (`false`)
  and the producer's (`true`) have the `Box`'s and the `io`. -/
  swH : Ptr → Tgt
  swB : Ptr × ι → Tgt
  swP : Ptr × ι → Tgt
  argOf : Tgt → Ptr ⊕ Bool × Ptr × ι
  hswH : ∀ p, argOf (swH p) = .inl p := by intros; rfl
  hswB : ∀ a, argOf (swB a) = .inr (false, a) := by intros; rfl
  hswP : ∀ a, argOf (swP a) = .inr (true, a) := by intros; rfl
  by_ : Ptr → ι → ConcM Tgt Unit
  by_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, by_ p io = byOf (σ := σ) Ev.wait ret fin p io) ∧ fin ret = pure ()
  prod : Ptr → ι → ConcM Tgt Unit
  prod_eq : ∃ (σ E : Type) (_ : Inhabited σ) (ret : E) (fin : E → ConcM Tgt Unit),
    (∀ p io, prod p io = prodOf (σ := σ) eb M.lock M.unlock C.signal ret fin p io) ∧
      fin ret = pure ()
  dispatch : Tgt → ConcM Tgt Unit
  /-- The helper stores 3 into the seed. -/
  dispatch_helper : ∀ tgt p, argOf tgt = .inl p →
    dispatch tgt = discard (ConcM.liftMem (store (α := BitVec 32) 4 p 3))
  dispatch_kid : ∀ tgt b p io, argOf tgt = .inr (b, p, io) →
    dispatch tgt = discard (if b then prod p io else by_ p io)
  main : ι → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∃ (σ E : Type) (ret : Except ErrName (BitVec 32) → E) (br : ThreadId → E) (rep stop : E)
      (again : E → Bool) (body : ι → Ptr → CM Tgt σ E)
      (k : Ptr → ι → ThreadId → E → CM Tgt σ E) (k₂ : Ptr → ι → ThreadId → ThreadId → E → CM Tgt σ E)
      (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → σ) (sOf bOf : σ → Ptr),
    (∀ io, main io = mainOf swH ret (restOf eb zM zC zE swB swP Ev.set ret br k bOf io) fin init
      sOf) ∧
      (∀ p io t u, k p io t (br u) = (do
        callC (M.lock p io)
        let e ← loop (body io p) again
        k₂ p io t u e)) ∧
      (∀ io p, body io p = bodyOf eb C.wait rep stop io p) ∧
      (∀ p io t u, k₂ p io t u stop = tailOf M.unlock Ev.set ret p io t u) ∧
      again rep = true ∧ again stop = false ∧ (∀ v, fin (ret v) = pure v) ∧
      ∀ p q, sOf (init p q) = p ∧ bOf (init p q) = q

end Zig.Late
