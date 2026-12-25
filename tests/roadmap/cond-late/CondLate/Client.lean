import CondLate.Cond
import Proofs.Shared.Late.Code

/-!
# A client whose condition starts after a join, for every `std.Io`

`late` of `cond_late.zig`: `main` spawns a helper and joins it, and stores the `Box` with its mutex, its
condition and an event only then; a bystander waits on the event while `main` and a producer use the
condition. `late_spec`: the result is 7 under every schedule. `late_safe`: no schedule gives an error (no
race, no deadlock, no panic). Both hold for **every implementation `F` of the futex contract**
(`IoFutexImpl`) and every `Io` whose vtable meets it.

The proof is `LateCode`'s (`Proofs/Shared/Late`), from the contracts of the mutex, the condition and the
event only (`Spec.lean`, `Cond.lean`). This file gives the translation's names and equations, and is
checked over both translations (`check.sh`).
-/

namespace CondLate.Client

open Zig Zig.Conc Zig.Late CondLate.Spec CondLate.Cond

variable [Ext] (F : IoFutexImpl Tgt)

/-- `late`'s generated code (`LateCode`), over every implementation `F` of the futex contract. -/
def lateCode : LateCode Tgt CondLate.Io where
  M := ioMutex F
  C := ioCond F
  Ev := ioEvent F
  eb := eb
  μM := Io_Mutex
  μC := Io_Condition
  μE := Io_Event
  zM := ({ state := { raw := .unlocked } } : Io_Mutex)
  zC := ({ state := { raw := Packed.ofBits (0 : BitVec 32) }, epoch := { raw := 0 } } : Io_Condition)
  zE := Io_Event.unset
  zM_bytes := by decide +kernel
  zC_bytes := by decide +kernel
  zE_bytes := by decide +kernel
  swH := .helper
  swB := .bystander
  swP := .producer
  argOf
    | .helper p => .inl p
    | .bystander a => .inr (false, a)
    | .producer a => .inr (true, a)
  by_ := bystander
  by_eq := ⟨bystanderLocals, bystanderExit, inferInstance, .ret, _, fun _ _ => rfl, rfl⟩
  prod := producer
  prod_eq := ⟨producerLocals, producerExit, inferInstance, .ret, _, fun _ _ => by
    simp only [producer, prodOf, pure_bind]; rfl, rfl⟩
  dispatch := dispatch
  dispatch_helper
    | .helper _, _, h => by
      cases h
      simp only [dispatch, helper, StateT.run'_eq, StateT.run_bind, StateT.run_pure, liftM, monadLift,
        MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind, map_bind, map_pure, bind_pure_unit]
  dispatch_kid
    | .bystander _, _, _, _, h => by cases h; rfl
    | .producer _, _, _, _, h => by cases h; rfl
  main := late
  main_eq := ⟨lateLocals, lateExit, .ret, .br30, .rep48, .br47, late.again48, late.loop48,
    fun p io t e => match e with
      | .br30 u => do
        callC (Io_Mutex_lockUncancelable p io)
        match ← loop (late.loop48 io p) late.again48 with
        | .br47 => tailOf Io_Mutex_unlock Io_Event_set .ret p io t u
        | e => pure e
      | e => pure e,
    fun p io t u e => match e with
      | .br47 => tailOf Io_Mutex_unlock Io_Event_set .ret p io t u
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun s b => { (default : lateLocals) with seed := s, b := b }, lateLocals.seed, lateLocals.b,
    fun _ => by simp only [late, mainOf, restOf, tailOf, bind_assoc, pure_bind]; rfl,
    fun _ _ _ _ => rfl,
    fun _ _ => by simp only [late.loop48, bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl,
    fun _ _ _ _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ## The results, for every `Io` -/

section Results

variable {F} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io : CondLate.Io} (hE : (Mem.ofGlobals σ₀ gs).Knows (F.Env slots io))

include henv hfit hE

/-- **`late` gives 7 under every schedule**: `main` read `v` after the producer added 4 to the helper's
3. -/
theorem late_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (late io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 :=
  (lateCode F).run_spec io hfit (fun _ h => h) (fun _ h => h) (fun _ h => h) hE env henv h

/-- **No run of `late` gives an error**: no data race, no deadlock, no panic. -/
theorem late_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (late io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (lateCode F).run_safe io hfit (fun _ h => h) (fun _ h => h) (fun _ h => h) hE env henv he

end Results

end CondLate.Client
