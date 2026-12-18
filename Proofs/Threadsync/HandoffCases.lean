import Proofs.Handoff.ThreadCode
import Proofs.Threadsync.EventCases
import Proofs.Threadsync.CondCases

/-!
# `threadsync.handoff` and `handoffAll` in the Zig 0.14.1 threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadHandoffCode`
(`Proofs/Handoff/ThreadCode.lean`), with its profile's `Thread.Mutex`, `Thread.Condition` and
`Thread.ResetEvent` contracts (`mutex`, `cond`, `event`: `Proofs/Threadsync/MutexCases.lean`,
`CondCases.lean`, `EventCases.lean`). The hand-off's code of 0.14.1 is 0.15.2's (the public
instances `Threadsync.HO.code`/`allCode`, `Proofs/Threadsync/Handoff.lean`) up to the namespace
and the `Box`'s mutex (here the `FutexImpl` record itself, there `mutexOf 0`), so `handoff_spec`,
`handoff_safe`, `handoffAll_spec` and `handoffAll_safe` are the structure's results at them, with
the public statements over this case's translation, in the case's `HO` namespace (as
`scripts/theorem-inventory.py`'s `derived_case` names them). The kernel-computed runs
(`handoff_completes`) are the public module's only. As there, the code equations are stated
before the instances. Edit the marked declarations in Handoff.lean and regenerate with
`python3 scripts/gen-integrity.py write-instances`.
-/

open Zig Zig.Conc Zig.Full Zig.Handoff

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.HO

open Threadsync.Gen.V0_14_1.H_6c696e7578

variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores. -/
abbrev box0 : Box :=
  { m := { impl := { state := { raw := 0 } } },
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

-- BEGIN case instances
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
  simp only [handoff, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]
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
  simp only [handoffAll, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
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
-- END case instances

/-- **`threadsync.handoff` gives 7 under every schedule** in this profile. -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv h

/-- **No run of `threadsync.handoff` gives an error** in this profile. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv

/-- **`threadsync.handoffAll` gives 7 under every schedule** in this profile. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffAllCode.run_spec env henv h

/-- **No run of `threadsync.handoffAll` gives an error** in this profile. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578.HO

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.HO

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

variable [Zig.Os.HasEnv]

/-- The `Box`'s start value, which `main` stores. -/
abbrev box0 : Box :=
  { m := { impl := { state := { raw := 0 } } },
    c := { impl := { state := { raw := 0 }, epoch := { raw := 0 } } },
    ready := false,
    done := { impl := { state := { raw := 0 } } },
    v := 0 }

-- BEGIN case instances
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
  simp only [handoff, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]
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
  simp only [handoffAll, ThreadHandoffCode.mainOf, ThreadHandoffCode.tailOf, pure_bind]
  rfl

/-- The `handoff` producer wakes `main` with the condition's `signal`. -/
def handoffCode : ThreadHandoffCode Tgt where
  M := mutex
  C := cond
  Ev := event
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
-- END case instances

/-- **`threadsync.handoff` gives 7 under every schedule** in this profile. -/
theorem handoff_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoff (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffCode.run_spec env henv h

/-- **No run of `threadsync.handoff` gives an error** in this profile. -/
theorem handoff_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o handoff (mem0 σ)).run ≠ some (.error e) :=
  handoffCode.run_safe env henv

/-- **`threadsync.handoffAll` gives 7 under every schedule** in this profile. -/
theorem handoffAll_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoffAllCode.run_spec env henv h

/-- **No run of `threadsync.handoffAll` gives an error** in this profile. -/
theorem handoffAll_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o handoffAll (mem0 σ)).run ≠ some (.error e) :=
  handoffAllCode.run_safe env henv

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.HO
