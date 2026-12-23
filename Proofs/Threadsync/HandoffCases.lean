import ZigLean.Witness
import Proofs.Shared.Handoff.ThreadCode
import ZigLean.Conc.RunResult
import Proofs.Threadsync.EventCases
import Proofs.Threadsync.CondCases

/-!
# `threadsync.handoff` and `handoffAll` in the threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadHandoffCode`
(`Proofs/Shared/Handoff/ThreadCode.lean`), with its profile's `Thread.Mutex`, `Thread.Condition` and
`Thread.ResetEvent` contracts (`mutex`, `cond`, `event`: `Proofs/Threadsync/MutexCases.lean`,
`CondCases.lean`, `EventCases.lean`). Each profile starts with a zeroed mutex (FutexImpl on
Linux, os_unfair_lock on macOS: `mutexCode.mutexOf 0`).
The public code equations, safety and result theorems and concrete completion witnesses are
checked against each translation. Edit the marked declarations in Handoff.lean and regenerate
with `python3 scripts/gen-integrity.py write-instances`.
-/

open Zig Zig.Conc Zig.Handoff

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.HO

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexCode.mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-! The handoffCode equations, stated before the instances (as fields, their `rfl`s ran past the
heartbeat limit): `dispatch`'s with the producer abstracted, `main`'s with its two matches as the
named `kH`/`finH` (`kA`/`finA`). -/

omit [Zig.Os.HasEnv] in
theorem dispatch_producer (p : Ptr) : dispatch (Tgt.producer p) = (fun _ => ()) <$> producer p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p)

omit [Zig.Os.HasEnv] in
theorem dispatch_producerAll (p : Ptr) :
    dispatch (Tgt.producerAll p) = (fun _ => ()) <$> producerAll p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producerAll p)

/-- `handoff`'s match after its loop: at the loop's end, the tail. -/
def kH (p : Ptr) (tid : ThreadId) : handoffExit → CM Tgt handoffLocals handoffExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoff`'s match on its exit. -/
def finH : handoffExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoff_eq : handoff = ThreadHandoffCode.mainOf Tgt.producer box0 mutex.lock
    handoff.loop12 handoff.again12 handoffExit.ret kH finH
    (fun p => { (default : handoffLocals) with b := p }) (fun s => s.b) := by
  simp only [handoff, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- `handoffAll`'s match after its loop: at the loop's end, the tail. -/
def kA (p : Ptr) (tid : ThreadId) : handoffAllExit → CM Tgt handoffAllLocals handoffAllExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoffAll`'s match on its exit. -/
def finA : handoffAllExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoffAll_eq : handoffAll = ThreadHandoffCode.mainOf Tgt.producerAll box0
    mutex.lock handoffAll.loop12 handoffAll.again12 handoffAllExit.ret kA finA
    (fun p => { (default : handoffAllLocals) with b := p }) (fun s => s.b) := by
  simp only [handoffAll, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producer _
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
  k := kH
  fin := finH
  main := handoff
  main_eq := handoff_eq

/-- The `handoffAll` producer wakes `main` with the condition's `broadcast`. -/
def handoffAllCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producerAll _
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
  k := kA
  fin := finA
  main := handoffAll
  main_eq := handoffAll_eq

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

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
  handoffAllCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578.HO

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.HO

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexCode.mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-! The handoffCode equations, stated before the instances (as fields, their `rfl`s ran past the
heartbeat limit): `dispatch`'s with the producer abstracted, `main`'s with its two matches as the
named `kH`/`finH` (`kA`/`finA`). -/

omit [Zig.Os.HasEnv] in
theorem dispatch_producer (p : Ptr) : dispatch (Tgt.producer p) = (fun _ => ()) <$> producer p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p)

omit [Zig.Os.HasEnv] in
theorem dispatch_producerAll (p : Ptr) :
    dispatch (Tgt.producerAll p) = (fun _ => ()) <$> producerAll p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producerAll p)

/-- `handoff`'s match after its loop: at the loop's end, the tail. -/
def kH (p : Ptr) (tid : ThreadId) : handoffExit → CM Tgt handoffLocals handoffExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoff`'s match on its exit. -/
def finH : handoffExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoff_eq : handoff = ThreadHandoffCode.mainOf Tgt.producer box0 mutex.lock
    handoff.loop12 handoff.again12 handoffExit.ret kH finH
    (fun p => { (default : handoffLocals) with b := p }) (fun s => s.b) := by
  simp only [handoff, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- `handoffAll`'s match after its loop: at the loop's end, the tail. -/
def kA (p : Ptr) (tid : ThreadId) : handoffAllExit → CM Tgt handoffAllLocals handoffAllExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoffAll`'s match on its exit. -/
def finA : handoffAllExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoffAll_eq : handoffAll = ThreadHandoffCode.mainOf Tgt.producerAll box0
    mutex.lock handoffAll.loop12 handoffAll.again12 handoffAllExit.ret kA finA
    (fun p => { (default : handoffAllLocals) with b := p }) (fun s => s.b) := by
  simp only [handoffAll, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producer _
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
  k := kH
  fin := finH
  main := handoff
  main_eq := handoff_eq

/-- The `handoffAll` producer wakes `main` with the condition's `broadcast`. -/
def handoffAllCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producerAll _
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
  k := kA
  fin := finA
  main := handoffAll
  main_eq := handoffAll_eq

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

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
  handoffAllCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.HO

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578.HO

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexCode.mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-! The handoffCode equations, stated before the instances (as fields, their `rfl`s ran past the
heartbeat limit): `dispatch`'s with the producer abstracted, `main`'s with its two matches as the
named `kH`/`finH` (`kA`/`finA`). -/

omit [Zig.Os.HasEnv] in
theorem dispatch_producer (p : Ptr) : dispatch (Tgt.producer p) = (fun _ => ()) <$> producer p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p)

omit [Zig.Os.HasEnv] in
theorem dispatch_producerAll (p : Ptr) :
    dispatch (Tgt.producerAll p) = (fun _ => ()) <$> producerAll p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producerAll p)

/-- `handoff`'s match after its loop: at the loop's end, the tail. -/
def kH (p : Ptr) (tid : ThreadId) : handoffExit → CM Tgt handoffLocals handoffExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoff`'s match on its exit. -/
def finH : handoffExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoff_eq : handoff = ThreadHandoffCode.mainOf Tgt.producer box0 mutex.lock
    handoff.loop12 handoff.again12 handoffExit.ret kH finH
    (fun p => { (default : handoffLocals) with b := p }) (fun s => s.b) := by
  simp only [handoff, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- `handoffAll`'s match after its loop: at the loop's end, the tail. -/
def kA (p : Ptr) (tid : ThreadId) : handoffAllExit → CM Tgt handoffAllLocals handoffAllExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoffAll`'s match on its exit. -/
def finA : handoffAllExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoffAll_eq : handoffAll = ThreadHandoffCode.mainOf Tgt.producerAll box0
    mutex.lock handoffAll.loop12 handoffAll.again12 handoffAllExit.ret kA finA
    (fun p => { (default : handoffAllLocals) with b := p }) (fun s => s.b) := by
  simp only [handoffAll, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producer _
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
  k := kH
  fin := finH
  main := handoff
  main_eq := handoff_eq

/-- The `handoffAll` producer wakes `main` with the condition's `broadcast`. -/
def handoffAllCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producerAll _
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
  k := kA
  fin := finA
  main := handoffAll
  main_eq := handoffAll_eq

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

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
  handoffAllCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578.HO

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.HO

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexCode.mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-! The handoffCode equations, stated before the instances (as fields, their `rfl`s ran past the
heartbeat limit): `dispatch`'s with the producer abstracted, `main`'s with its two matches as the
named `kH`/`finH` (`kA`/`finA`). -/

omit [Zig.Os.HasEnv] in
theorem dispatch_producer (p : Ptr) : dispatch (Tgt.producer p) = (fun _ => ()) <$> producer p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p)

omit [Zig.Os.HasEnv] in
theorem dispatch_producerAll (p : Ptr) :
    dispatch (Tgt.producerAll p) = (fun _ => ()) <$> producerAll p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producerAll p)

/-- `handoff`'s match after its loop: at the loop's end, the tail. -/
def kH (p : Ptr) (tid : ThreadId) : handoffExit → CM Tgt handoffLocals handoffExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoff`'s match on its exit. -/
def finH : handoffExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoff_eq : handoff = ThreadHandoffCode.mainOf Tgt.producer box0 mutex.lock
    handoff.loop12 handoff.again12 handoffExit.ret kH finH
    (fun p => { (default : handoffLocals) with b := p }) (fun s => s.b) := by
  simp only [handoff, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- `handoffAll`'s match after its loop: at the loop's end, the tail. -/
def kA (p : Ptr) (tid : ThreadId) : handoffAllExit → CM Tgt handoffAllLocals handoffAllExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoffAll`'s match on its exit. -/
def finA : handoffAllExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoffAll_eq : handoffAll = ThreadHandoffCode.mainOf Tgt.producerAll box0
    mutex.lock handoffAll.loop12 handoffAll.again12 handoffAllExit.ret kA finA
    (fun p => { (default : handoffAllLocals) with b := p }) (fun s => s.b) := by
  simp only [handoffAll, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producer _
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
  k := kH
  fin := finH
  main := handoff
  main_eq := handoff_eq

/-- The `handoffAll` producer wakes `main` with the condition's `broadcast`. -/
def handoffAllCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producerAll _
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
  k := kA
  fin := finA
  main := handoffAll
  main_eq := handoffAll_eq

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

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
  handoffAllCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.HO

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e.HO

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances

-- `main`'s condition and event waits reach the translated `std.time.Timer` (OSK-01): the results
-- hold for every OS environment.
variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev box0 : Box :=
  { m := mutexCode.mutexOf 0,
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

/-! The handoffCode equations, stated before the instances (as fields, their `rfl`s ran past the
heartbeat limit): `dispatch`'s with the producer abstracted, `main`'s with its two matches as the
named `kH`/`finH` (`kA`/`finA`). -/

omit [Zig.Os.HasEnv] in
theorem dispatch_producer (p : Ptr) : dispatch (Tgt.producer p) = (fun _ => ()) <$> producer p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p)

omit [Zig.Os.HasEnv] in
theorem dispatch_producerAll (p : Ptr) :
    dispatch (Tgt.producerAll p) = (fun _ => ()) <$> producerAll p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producerAll p)

/-- `handoff`'s match after its loop: at the loop's end, the tail. -/
def kH (p : Ptr) (tid : ThreadId) : handoffExit → CM Tgt handoffLocals handoffExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoff`'s match on its exit. -/
def finH : handoffExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoff_eq : handoff = ThreadHandoffCode.mainOf Tgt.producer box0 mutex.lock
    handoff.loop12 handoff.again12 handoffExit.ret kH finH
    (fun p => { (default : handoffLocals) with b := p }) (fun s => s.b) := by
  simp only [handoff, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- `handoffAll`'s match after its loop: at the loop's end, the tail. -/
def kA (p : Ptr) (tid : ThreadId) : handoffAllExit → CM Tgt handoffAllLocals handoffAllExit
  | .br11 => ThreadHandoffCode.tailOf mutex.unlock event.wait .ret p tid
  | e => pure e

/-- `handoffAll`'s match on its exit. -/
def finA : handoffAllExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

theorem handoffAll_eq : handoffAll = ThreadHandoffCode.mainOf Tgt.producerAll box0
    mutex.lock handoffAll.loop12 handoffAll.again12 handoffAllExit.ret kA finA
    (fun p => { (default : handoffAllLocals) with b := p }) (fun s => s.b) := by
  simp only [handoffAll, ThreadHandoffCode.mainOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.signal
  hwake := .inl rfl
  producer := producer
  producer_eq _ := by simp only [producer, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producer _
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
  k := kH
  fin := finH
  main := handoff
  main_eq := handoff_eq

/-- The `handoffAll` producer wakes `main` with the condition's `broadcast`. -/
def handoffAllCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
  c_ok := by decide
  hC := rfl
  eb := .loose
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
  wake := cond.broadcast
  hwake := .inr rfl
  producer := producerAll
  producer_eq _ := by simp only [producerAll, ThreadHandoffCode.producerOf, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_producerAll _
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
  k := kA
  fin := finA
  main := handoffAll
  main_eq := handoffAll_eq

/-! ## The results -/

/-- **`threadsync.handoff` gives 7 under every schedule** (every oracle `o`, every `fuel`). -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoff` gives an error**: no data race, no deadlock at a futex, no
panic, under every schedule. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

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
  handoffAllCode.run_spec env henv (gs := []) (by decide) .emp .emp .emp h

/-- **No run of `threadsync.handoffAll` gives an error**: no data race, no deadlock at a futex,
no panic, under every schedule. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv (gs := []) (by decide) .emp .emp .emp

omit [Zig.Os.HasEnv] in
/-- One schedule of `handoffAll` completes (as `handoff_completes`): 7 within fuel 1000 under the
oracle that always picks option 0. -/
theorem handoffAll_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@handoffAll ⟨Os.Env.example⟩) (mem0 σ)) = some 7 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e.HO
