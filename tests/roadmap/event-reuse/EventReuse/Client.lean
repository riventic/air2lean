import EventReuse.Spec
import Proofs.Shared.EventRounds.Code

/-!
# A client that uses std's `Io.Event` twice, for every `std.Io`

`twice` of `event_reuse.zig`: `main` waits on the event, resets it and waits on it again.
`twice_spec`: the result is 36 under every schedule, so the first wait returned after the first
task's store and before the second one's, and the second wait after the second's. `twice_safe`: no
schedule gives an error (no race, no deadlock, no failed assertion on `isSet`, no panic). Both hold
for **every implementation `F` of the futex contract** (`IoFutexImpl`) and every `Io` whose vtable
meets it.

The proof is `TwiceCode`'s (`Proofs/Shared/EventRounds`), from the contracts of the mutex and the
event only (`Spec.lean`). This file gives the translation's names and equations.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.EventRounds Zig.EventRounds.TwiceCode EventReuse.Spec

variable [Ext] (F : IoFutexImpl Tgt)

/-- `twice`'s generated code (`TwiceCode`), over every implementation `F` of the futex contract. -/
def twiceCode : TwiceCode Tgt EventReuse.Io where
  M := ioMutex F
  Ev := ioEvent F
  asrt := debug_assert
  wait := waitPlain (ioEvent F)
  add := add
  add_eq := ⟨addLocals, addExit, inferInstance, .ret, _, fun _ _ => rfl, rfl⟩
  next := next
  next_eq := ⟨nextLocals, nextExit, inferInstance, .ret, _, fun _ _ => by
    simp only [next, nextOf, waitPlain, bind_assoc, pure_bind]
    rfl, fun _ => rfl⟩
  sw := .add
  argOf | .add a => some a
  dispatch := dispatch
  dispatch_eq | .add _, _, h => by cases h; rfl
  β := Box
  z := { m := { state := { raw := .unlocked } }, ev := .unset, v := 0 }
  main := twice
  main_eq := ⟨twiceLocals, twiceExit, .ret, .br18,
    fun p io x t e => match e with
      | .br18 u => tailOf next .ret p io x t u
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : twiceLocals) with b := p }, twiceLocals.b,
    fun _ => by simp only [twice, mainOf, tailOf, pure_bind]; rfl,
    fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The results, for every `Io` -/

section Results

variable {F} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io : EventReuse.Io} (hE : (Mem.ofGlobals σ₀ gs).Knows (F.Env slots io))

include henv hfit hE

/-- **`twice` gives 36 under every schedule**: the first wait returned after the first task's
store, the second after both. -/
theorem twice_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 36 :=
  (twiceCode F).run_spec io hfit (fun _ h => h) (fun _ h => h) hE
    (.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ₀ gs).1))
    (letI := (twiceCode F).site gs (F.Env slots io); (twiceCode F).waitPlain_ok io gives _) env henv h

/-- **No run of `twice` gives an error**: no data race, no deadlock, no failed assertion on
`isSet`, no panic. -/
theorem twice_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (twiceCode F).run_safe io hfit (fun _ h => h) (fun _ h => h) hE
    (.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ₀ gs).1))
    (letI := (twiceCode F).site gs (F.Env slots io); (twiceCode F).waitPlain_ok io gives _) env henv he

end Results

end EventReuse.Client
