import Proofs.Handoff.IoCode
import Proofs.Sync.Cond
import Proofs.Sync.Event
import ZigLean.Conc.RunResult

/-!
# `handoff` and `handoffAll` over all schedules

`handoff` spawns a producer. The producer sets `v = 7` and `ready = true` under an `Io.Mutex`,
signals an `Io.Condition` and sets an `Io.Event`. `main` waits on the condition until `ready`,
reads `v`, waits on the event and joins the producer. `handoffAll` is the same hand-off with a
producer (`producerAll`) that calls `Io.Condition.broadcast` in place of `signal`; each program
has one waiter, `main`. All three sync objects are translated from Zig's std code (0.16.0; the
0.17.1 translation of these programs is the same code); the futex under them is the model. The
result is 7 under every schedule (`handoff_spec`, `handoffAll_spec`), and no schedule gives an
error (`handoff_safe`, `handoffAll_safe`): no data race, no deadlock at a futex, no `unreachable`.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the contracts of the sync objects (`MutexImpl`, `CondImpl`, `EventImpl`). It is stated once, over
the `Io` hand-off's code structure `IoHandoffCode` (`Proofs/Handoff/IoCode.lean`: the walks of
`main` and the producer and the results, for every translation and every implementation of the
three contracts; the protocol and its steps are `Proofs/Handoff/`, once for every version). This
file has no walk: it gives the two programs' generated code as instances (`code`, `allCode`: this
translation's names, its code equations, and its `Io.Mutex`, `Io.Condition` and `Io.Event` as
`Sync.ioMutex`, `Sync.ioCond` and `Sync.ioEvent`), and the theorems are the structure's results at
them. The signal's wake-up is the contract's `CondImpl.signal_wp`, the broadcast's
`CondImpl.broadcast_wp`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.Handoff Sync

namespace Sync.Handoff

/-- `handoff`'s generated code is the `Io` hand-off's (`IoHandoffCode`): its producer wakes
`main` with the condition's `signal`. -/
def code : IoHandoffCode Tgt where
  M := ioMutex
  C := ioCond
  Ev := ioEvent
  hM := rfl
  hC := rfl
  μM := Io_Mutex
  μC := Io_Condition
  μE := Io_Event
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zC := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
      atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
  zE := Io_Event.unset
  zM_bytes := by decide +kernel
  zC_bytes := by decide +kernel
  zE_bytes := by decide +kernel
  sw := Tgt.producer
  prodOf
    | .producer p => some p
    | _ => none
  hsw _ := rfl
  σp := producerLocals
  Ep := producerExit
  pret := .ret
  pfin
    | .ret => pure ()
  pfin_ret := rfl
  wake := ioCond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffLocals
  init p := { (default : handoffLocals) with b := p }
  bOf s := s.b
  b_init _ := rfl
  E := handoffExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoff.again24
  body := handoff.loop24
  body_eq _ _ := by
    simp only [handoff.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf ioMutex.unlock ioEvent.wait .ret io p tid
    | e => pure e
  k_stop _ _ _ := rfl
  fin
    | .ret v => pure v
    | _ => throw .panic
  fin_ret _ := rfl
  main := handoff
  main_eq _ := by
    simp only [handoff, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-- `handoffAll`'s generated code is the `Io` hand-off's (`IoHandoffCode`): its producer wakes
`main` with the condition's `broadcast`. -/
def allCode : IoHandoffCode Tgt where
  M := ioMutex
  C := ioCond
  Ev := ioEvent
  hM := rfl
  hC := rfl
  μM := Io_Mutex
  μC := Io_Condition
  μE := Io_Event
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zC := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
      atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
  zE := Io_Event.unset
  zM_bytes := by decide +kernel
  zC_bytes := by decide +kernel
  zE_bytes := by decide +kernel
  sw := Tgt.producerAll
  prodOf
    | .producerAll p => some p
    | _ => none
  hsw _ := rfl
  σp := producerAllLocals
  Ep := producerAllExit
  pret := .ret
  pfin
    | .ret => pure ()
  pfin_ret := rfl
  wake := ioCond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffAllLocals
  init p := { (default : handoffAllLocals) with b := p }
  bOf s := s.b
  b_init _ := rfl
  E := handoffAllExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoffAll.again24
  body := handoffAll.loop24
  body_eq _ _ := by
    simp only [handoffAll.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf ioMutex.unlock ioEvent.wait .ret io p tid
    | e => pure e
  k_stop _ _ _ := rfl
  fin
    | .ret v => pure v
    | _ => throw .panic
  fin_ret _ := rfl
  main := handoffAll
  main_eq _ := by
    simp only [handoffAll, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  code.run_spec env henv io h

/-- **No run of `handoff` gives an error**: no data race, no deadlock at a futex, no
`unreachable`, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io

/-- One schedule completes: under the oracle that always picks option 0, the `Io.Condition` handoff returns 7 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
`zig_run` set has unfolded its path (`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem handoff_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (handoff ⟨⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`handoffAll` gives 7 under every schedule** (every oracle `o`, every `fuel`): the hand-off
whose producer calls `Io.Condition.broadcast`, through the condition contract's
`CondImpl.broadcast_wp`. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  allCode.run_spec env henv io h

/-- **No run of `handoffAll` gives an error**: no data race, no deadlock at a futex, no
`unreachable`, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run ≠ some (.error e) :=
  allCode.run_safe env henv io

/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (handoffAll ⟨⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.Handoff
