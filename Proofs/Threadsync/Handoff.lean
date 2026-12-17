import Proofs.Handoff.ThreadCode
import Proofs.Threadsync.Cond
import Proofs.Threadsync.Event
import ZigLean.Conc.RunResult

/-!
# `threadsync.handoff` over all schedules

`handoff` spawns a producer. The producer sets `v = 7` and `ready = true` under a `Thread.Mutex`,
signals a `Thread.Condition` and sets a `Thread.ResetEvent`. `main` waits on the condition until
`ready`, reads `v`, waits on the event and joins the producer. All three sync objects are translated
from Zig 0.15.2's std code (Linux, macOS, aarch64-linux); the futex under them is the model. The
result is 7 under every schedule (`handoff_spec`), and no schedule gives an error (`handoff_safe`):
no data race, no deadlock at a futex, no `unreachable`.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the contracts of the sync objects (`MutexImpl`, `CondImpl`, `EventImpl`). It is stated once, over
the `std.Thread` hand-off's code structure `ThreadHandoffCode` (`Proofs/Handoff/ThreadCode.lean`:
the walks of `main` and the producer and the results, for every translation and every
implementation of the three contracts; the protocol and its steps are `Proofs/Handoff/`, once for
every version). This file has no walk: it gives the two programs' generated code as instances
(`code`, `allCode`: this translation's names, its code equations, and its `Thread.Mutex`,
`Thread.Condition` and `Thread.ResetEvent` as `Threadsync.threadMutex`, `Threadsync.threadCond` and
`Threadsync.resetEvent`), and the theorems are the structure's results at them. The golden cases'
instances are in `Proofs/Threadsync/HandoffCases.lean`.

`handoffAll` is the same hand-off with a producer (`producerAll`) that calls
`Thread.Condition.broadcast` in place of `signal`: its wake-up is the contract's broadcast
(`Handoff.wp_broadcast`, from `CondImpl.broadcast_wp`). The program has one waiter, `main`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.Handoff Threadsync

namespace Threadsync.HO

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-- `handoff`'s generated code is the `std.Thread` hand-off's (`ThreadHandoffCode`): its producer
wakes `main` with the condition's `signal`. -/
def code : ThreadHandoffCode Tgt where
  M := threadMutex
  C := threadCond
  Ev := resetEvent
  c_ok := by decide
  hC := rfl
  μB := Box
  zB := box0
  zB_bytes := by decide +kernel
  sw := Tgt.producer
  prodOf
    | .producer p => some p
    | _ => none
  σp := producerLocals
  Ep := producerExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := threadCond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffLocals
  init p := { (default : handoffLocals) with b := p }
  bOf s := s.b
  E := handoffExit
  ret := .ret
  stop := .br11
  rep := .rep12
  again := handoff.again12
  body := handoff.loop12
  body_eq _ := by
    simp only [handoff.loop12, ThreadHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p tid
    | .br11 => ThreadHandoffCode.tailOf threadMutex.unlock resetEvent.wait .ret p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoff
  main_eq := by
    simp only [handoff, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]; rfl

/-- `handoffAll`'s generated code is the `std.Thread` hand-off's (`ThreadHandoffCode`): its
producer wakes `main` with the condition's `broadcast`. -/
def allCode : ThreadHandoffCode Tgt where
  M := threadMutex
  C := threadCond
  Ev := resetEvent
  c_ok := by decide
  hC := rfl
  μB := Box
  zB := box0
  zB_bytes := by decide +kernel
  sw := Tgt.producerAll
  prodOf
    | .producerAll p => some p
    | _ => none
  σp := producerAllLocals
  Ep := producerAllExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := threadCond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffAllLocals
  init p := { (default : handoffAllLocals) with b := p }
  bOf s := s.b
  E := handoffAllExit
  ret := .ret
  stop := .br11
  rep := .rep12
  again := handoffAll.again12
  body := handoffAll.loop12
  body_eq _ := by
    simp only [handoffAll.loop12, ThreadHandoffCode.bodyOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  k p tid
    | .br11 => ThreadHandoffCode.tailOf threadMutex.unlock resetEvent.wait .ret p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoffAll
  main_eq := by
    simp only [handoffAll, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  code.run_spec env henv h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

omit [Zig.Os.HasEnv] in
/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Condition` handoff returns 7 within
fuel 1000, from `mem0` with the translation's spawn policy, in the example OS environment
(`Os.Env.example`; the run reads no clock). The kernel computes the run once the loops on its path
are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of programs with
loops). -/
theorem handoff_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoff ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`threadsync.handoffAll` gives 7 under every schedule** (every oracle `o`, every `fuel`):
the hand-off whose producer calls `Thread.Condition.broadcast`, through the condition
contract's `CondImpl.broadcast_wp`. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  allCode.run_spec env henv h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  allCode.run_safe env henv

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Threadsync.HO
