import Proofs.Sync.Gate.IoCode
import Proofs.Sync.Cond
import ZigLean.Conc.RunResult

/-!
# `gatePair`: two waiters, one broadcast

`gatePair` spawns two threads (`gateWaiter`). Each locks an `Io.Mutex`, waits on an
`Io.Condition` until the gate's `open` is set, counts itself (`n += 1`) and unlocks. The main
thread opens the gate (`gateOpen`: `open = true` under the mutex, then one
`Io.Condition.broadcast`), joins both waiters and returns `n`, 2. With `signal` in place of the
`broadcast` the program is wrong: when both waiters sleep in their wait before the gate opens, the
signal wakes one, and `main`'s join of the other waits for good.

The result is 2 under every schedule (`gatePair_spec`), and no schedule gives an error
(`gatePair_safe`): no data race, no deadlock at a futex, no `unreachable`. Both are stated once,
over the `Io` gate's code structure `IoGateCode` (`Proofs/Sync/Gate/IoCode.lean`: the walks of `main`
and the waiters and the results, for every translation and every implementation of the mutex and
condition contracts; the protocol and its steps are `Proofs/Sync/Gate/`). This file gives the program's
generated code as an instance (`code`: this translation's names, its code equations, and its
`Io.Mutex` and `Io.Condition` as `Sync.ioMutex` and `Sync.ioCond`, translated from Zig's std code,
0.16.0; the futex under them is the model). The broadcast's wake-up of both waiters is the
contract's `CondImpl.broadcast_wp`.

`gatePair_completes` is one kernel-computed run of the translated code under the schedule where
both waiters sleep before the gate opens: the waiters run whenever they can, then the main thread
opens the gate. The mutant `gate-broadcast-is-signal` (`tests/roadmap/cond-broadcast/mutations.py`)
deadlocks under it. That every schedule completes (a fair scheduler runs `gatePair` to its end) is
open: the partial results above say what a finished run returns and that no run fails, not that a
run finishes (register C14; fairness, C13).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Gate Sync

namespace Sync.Gate

/-- `gatePair`'s generated code is the `Io` gate's (`IoGateCode`): `main` opens the gate with the
condition's `broadcast`. -/
def code : IoGateCode Tgt where
  M := ioMutex
  C := ioCond
  eb := .loose
  hM := rfl
  hC := rfl
  μM := Io_Mutex
  μC := Io_Condition
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zC := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
      atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
  zM_bytes := by decide +kernel
  zC_bytes := by decide +kernel
  sw := Tgt.gateWaiter
  kidOf
    | .gateWaiter p => some p
    | _ => none
  σw := gateWaiterLocals
  Ew := gateWaiterExit
  wret := .ret
  wstop := .br5
  wrep := .rep6
  wagain := gateWaiter.again6
  wfin
    | .ret => pure ()
    | _ => throw .panic
  body := gateWaiter.loop6
  body_eq _ := by
    simp only [gateWaiter.loop6, IoGateCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  wk p
    | .br5 => IoGateCode.cntOf ioMutex.unlock .ret p
    | e => pure e
  wk_stop _ := by simp only [IoGateCode.cntOf]
  waiter := gateWaiter
  waiter_eq _ := by
    simp only [gateWaiter, IoGateCode.waiterOf, IoGateCode.cntOf, pure_bind]; rfl
  σo := gateOpenLocals
  Eo := gateOpenExit
  oret := .ret
  ofin
    | .ret => pure ()
  gopen := gateOpen
  gopen_eq _ := by simp only [gateOpen, IoGateCode.openOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := gatePairLocals
  init p := { (default : gatePairLocals) with g := p }
  bOf s := s.g
  E := gatePairExit
  ret := .ret
  br := .br19
  k p t₁
    | .br19 t₂ => IoGateCode.tailOf gateOpen .ret p t₁ t₂
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := gatePair
  main_eq _ := by
    simp only [gatePair, IoGateCode.mainOf, IoGateCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`gatePair` gives 2 under every schedule** (every oracle `o`, every `fuel`): the broadcast
wakes both waiters, and each counts itself. -/
theorem gatePair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp h

/-- **No run of `gatePair` gives an error**: no data race, no deadlock at a futex, no
`unreachable`, under every schedule. -/
theorem gatePair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp

/-- The waiters first: at every turn the last thread that can go on (a waiter whenever one can;
each `1` is a turn with `main` and one waiter ready), and option 0 at every other choice (a futex
wait that would sleep sleeps). So `main` runs only while no waiter can go on: before the gate
opens, both waiters sleep in the condition's wait. -/
def waitersFirst : Nat → Nat := fun i =>
  [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1].getD i 0

/-- One schedule completes with both waiters asleep before the gate opens (`waitersFirst`):
`gatePair` returns 2 within fuel 1000, from `mem0` with the translation's spawn policy. The
kernel computes the run once the `zig_run` set has unfolded its path (`docs/proof-tools.md`,
concrete runs of programs with loops). -/
theorem gatePair_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 waitersFirst (gatePair ⟨⟩)
      (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.Gate
