import Proofs.Shared.Handoff.IoCode
import Proofs.Sync.CondCases
import Proofs.Sync.EventCases

/-!
# `handoff` and `handoffAll` over all schedules, for the Sync golden cases

`Proofs/Sync/Handoff.lean` for each golden case's translation: Zig 0.17.1 Linux
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`), Zig 0.16.0 Linux
(`Proofs/Sync/Gen/V0_16_0/H_6c696e7578/Gen.lean`) and Zig 0.16.0 Darwin
(`Proofs/Sync/Gen/V0_16_0/H_64617277696e/Gen.lean`). It repeats no walk: the walks and the results
are `IoHandoffCode`'s (`Proofs/Shared/Handoff/IoCode.lean`), once for every translation and every
implementation of the contracts. This file gives each translation's names and code equations
(`code`, `allCode`) with its `Io.Mutex`, `Io.Condition` and `Io.Event` contracts
(`Proofs/Sync/MutexCases.lean`, `CondCases.lean`, `EventCases.lean`). The theorems have the public
theorems' statements word for word, over each translation's names
(`assurance/theorem-list.json`: `cases`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.Handoff

open Sync.Gen.V0_17_1.H_6c696e7578

/-- The `Box`'s sync objects in the Zig 0.17.1 translation (as `Sync.Handoff.objs`). -/
def objs : IoBoxObjs Tgt where
  M := mutex
  C := cond
  Ev := event
  eb := .std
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

/-- `handoff`'s generated code in the Zig 0.17.1 translation (as `Sync.Handoff.code`). -/
def code : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producer
  prodOf
    | .producer p => some p
    | _ => none
  σp := producerLocals
  Ep := producerExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffLocals
  init p := { (default : handoffLocals) with b := p }
  bOf s := s.b
  E := handoffExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoff.again24
  body := handoff.loop24
  body_eq _ _ := by
    simp only [handoff.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoff
  main_eq _ := by
    simp only [handoff, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-- `handoffAll`'s generated code in the Zig 0.17.1 translation (as `Sync.Handoff.allCode`). -/
def allCode : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producerAll
  prodOf
    | .producerAll p => some p
    | _ => none
  σp := producerAllLocals
  Ep := producerAllExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffAllLocals
  init p := { (default : handoffAllLocals) with b := p }
  bOf s := s.b
  E := handoffAllExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoffAll.again24
  body := handoffAll.loop24
  body_eq _ _ := by
    simp only [handoffAll.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoffAll
  main_eq _ := by
    simp only [handoffAll, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig 0.17.1
translation. -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoff` gives an error** in the Zig 0.17.1 translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

/-- **`handoffAll` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.17.1 translation: the hand-off whose producer calls `Io.Condition.broadcast`. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  allCode.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoffAll` gives an error** in the Zig 0.17.1 translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run ≠ some (.error e) :=
  allCode.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

end Sync.CaseContracts.V0_17_1.H_6c696e7578.Handoff

namespace Sync.CaseContracts.V0_16_0.H_6c696e7578.Handoff

open Sync.Gen.V0_16_0.H_6c696e7578

/-- The `Box`'s sync objects in the Zig 0.16.0 Linux translation (as `Sync.Handoff.objs`). -/
def objs : IoBoxObjs Tgt where
  M := mutex
  C := cond
  Ev := event
  eb := .loose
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

/-- `handoff`'s generated code in the Zig 0.16.0 Linux translation (as `Sync.Handoff.code`). -/
def code : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producer
  prodOf
    | .producer p => some p
    | _ => none
  σp := producerLocals
  Ep := producerExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffLocals
  init p := { (default : handoffLocals) with b := p }
  bOf s := s.b
  E := handoffExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoff.again24
  body := handoff.loop24
  body_eq _ _ := by
    simp only [handoff.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoff
  main_eq _ := by
    simp only [handoff, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-- `handoffAll`'s generated code in the Zig 0.16.0 Linux translation (as
`Sync.Handoff.allCode`). -/
def allCode : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producerAll
  prodOf
    | .producerAll p => some p
    | _ => none
  σp := producerAllLocals
  Ep := producerAllExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffAllLocals
  init p := { (default : handoffAllLocals) with b := p }
  bOf s := s.b
  E := handoffAllExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoffAll.again24
  body := handoffAll.loop24
  body_eq _ _ := by
    simp only [handoffAll.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoffAll
  main_eq _ := by
    simp only [handoffAll, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig 0.16.0
Linux translation. -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoff` gives an error** in the Zig 0.16.0 Linux translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

/-- **`handoffAll` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.16.0 Linux translation: the hand-off whose producer calls `Io.Condition.broadcast`. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  allCode.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoffAll` gives an error** in the Zig 0.16.0 Linux translation: no data race,
no deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run ≠ some (.error e) :=
  allCode.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

end Sync.CaseContracts.V0_16_0.H_6c696e7578.Handoff

namespace Sync.CaseContracts.V0_16_0.H_64617277696e.Handoff

open Sync.Gen.V0_16_0.H_64617277696e

/-- The `Box`'s sync objects in the Zig 0.16.0 Darwin translation (as `Sync.Handoff.objs`). -/
def objs : IoBoxObjs Tgt where
  M := mutex
  C := cond
  Ev := event
  eb := .loose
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

/-- `handoff`'s generated code in the Zig 0.16.0 Darwin translation (as `Sync.Handoff.code`). -/
def code : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producer
  prodOf
    | .producer p => some p
    | _ => none
  σp := producerLocals
  Ep := producerExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffLocals
  init p := { (default : handoffLocals) with b := p }
  bOf s := s.b
  E := handoffExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoff.again24
  body := handoff.loop24
  body_eq _ _ := by
    simp only [handoff.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoff
  main_eq _ := by
    simp only [handoff, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-- `handoffAll`'s generated code in the Zig 0.16.0 Darwin translation (as
`Sync.Handoff.allCode`). -/
def allCode : IoHandoffCode Tgt where
  toIoBoxObjs := objs
  sw := Tgt.producerAll
  prodOf
    | .producerAll p => some p
    | _ => none
  σp := producerAllLocals
  Ep := producerAllExit
  pret := .ret
  pfin
    | .ret => pure ()
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, IoHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σ := handoffAllLocals
  init p := { (default : handoffAllLocals) with b := p }
  bOf s := s.b
  E := handoffAllExit
  ret := .ret
  stop := .br23
  rep := .rep24
  again := handoffAll.again24
  body := handoffAll.loop24
  body_eq _ _ := by
    simp only [handoffAll.loop24, IoHandoffCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k io p tid
    | .br23 => IoHandoffCode.tailOf mutex.unlock event.wait .ret io p tid
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := handoffAll
  main_eq _ := by
    simp only [handoffAll, IoHandoffCode.mainOf, IoHandoffCode.tailOf, pure_bind]; rfl

/-! ## The results -/

/-- **`handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig 0.16.0
Darwin translation. -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  code.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoff` gives an error** in the Zig 0.16.0 Darwin translation: no data race, no
deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoff io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

/-- **`handoffAll` gives 7 under every schedule** (every oracle `o`, every `fuel`), in the Zig
0.16.0 Darwin translation: the hand-off whose producer calls `Io.Condition.broadcast`. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  allCode.run_spec env henv io (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `handoffAll` gives an error** in the Zig 0.16.0 Darwin translation: no data race,
no deadlock at a futex, no `unreachable`, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (handoffAll io) (mem0 σ)).run ≠ some (.error e) :=
  allCode.run_safe env henv io (gs := []) (by decide) .emp .emp .emp

end Sync.CaseContracts.V0_16_0.H_64617277696e.Handoff
