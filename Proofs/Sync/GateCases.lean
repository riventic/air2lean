import Proofs.Sync.Gate.IoCode
import Proofs.Sync.CondCases

/-!
# `gatePair` over all schedules, for the Sync golden cases

`Proofs/Sync/Gate.lean` for each golden case's translation: Zig 0.17.1 Linux
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`), Zig 0.16.0 Linux
(`Proofs/Sync/Gen/V0_16_0/H_6c696e7578/Gen.lean`) and Zig 0.16.0 Darwin
(`Proofs/Sync/Gen/V0_16_0/H_64617277696e/Gen.lean`). It repeats no walk: the walks and the results
are `IoGateCode`'s (`Proofs/Sync/Gate/IoCode.lean`), once for every translation and every
implementation of the contracts. This file gives each translation's names and code equations
(`code`) with its `Io.Mutex` and `Io.Condition` contracts (`Proofs/Sync/MutexCases.lean`,
`CondCases.lean`). The theorems have the public theorems' statements word for word, over each
translation's names (`assurance/theorem-list.json`: `cases`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Gate

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.Gate

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `gatePair`'s generated code in the Zig 0.17.1 translation (as `Sync.Gate.code`). -/
def code : IoGateCode Tgt where
  M := mutex
  C := cond
  eb := .std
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
    | .br5 => IoGateCode.cntOf mutex.unlock .ret p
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

/-- **`gatePair` gives 2 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.17.1 translation. -/
theorem gatePair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp h

/-- **No run of `gatePair` gives an error** in the Zig 0.17.1 translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem gatePair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp

end Sync.CaseContracts.V0_17_1.H_6c696e7578.Gate

namespace Sync.CaseContracts.V0_16_0.H_6c696e7578.Gate

open Sync.Gen.V0_16_0.H_6c696e7578

/-- `gatePair`'s generated code in the Zig 0.16.0 Linux translation (as `Sync.Gate.code`). -/
def code : IoGateCode Tgt where
  M := mutex
  C := cond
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
    | .br5 => IoGateCode.cntOf mutex.unlock .ret p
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

/-- **`gatePair` gives 2 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.16.0 Linux translation. -/
theorem gatePair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp h

/-- **No run of `gatePair` gives an error** in the Zig 0.16.0 Linux translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem gatePair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp

end Sync.CaseContracts.V0_16_0.H_6c696e7578.Gate

namespace Sync.CaseContracts.V0_16_0.H_64617277696e.Gate

open Sync.Gen.V0_16_0.H_64617277696e

/-- `gatePair`'s generated code in the Zig 0.16.0 Darwin translation (as `Sync.Gate.code`). -/
def code : IoGateCode Tgt where
  M := mutex
  C := cond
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
    | .br5 => IoGateCode.cntOf mutex.unlock .ret p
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

/-- **`gatePair` gives 2 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.16.0 Darwin translation. -/
theorem gatePair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp h

/-- **No run of `gatePair` gives an error** in the Zig 0.16.0 Darwin translation: no data race,
no deadlock at a futex, no `unreachable`, under every schedule. -/
theorem gatePair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (gatePair io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp

end Sync.CaseContracts.V0_16_0.H_64617277696e.Gate
