import ZigLean.Witness
import ZigLean.Conc.RunResult
import Proofs.Threadsync.WaitGroup.Code
import Proofs.Threadsync.EventCases
import Proofs.Threadsync.MutexCases

/-!
# `threadsync.waitGroup` in the Linux threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadWaitGroupCode`
(`Proofs/Threadsync/WaitGroup/Code.lean`), with its profile's `Thread.Mutex` and
`Thread.ResetEvent` contracts and `debug.assert` (`mutex`, `event`, `futexCode`:
`Proofs/Threadsync/MutexCases.lean`, `EventCases.lean`, `DeadlineInitCases.lean`). Each Linux profile checks the public equations,
result, safety and completion theorems against its own generated code. Edit the marked declarations
in WaitGroup.lean and regenerate with `python3 scripts/gen-integrity.py write-instances`.
-/

open Zig Zig.Conc Zig.Full

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.WG

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = Threadsync.WG.ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, Threadsync.WG.ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Ev := event
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, Threadsync.WG.ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, Threadsync.WG.ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, Threadsync.WG.ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, Threadsync.WG.ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578.WG

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.WG

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = Threadsync.WG.ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, Threadsync.WG.ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Ev := event
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, Threadsync.WG.ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, Threadsync.WG.ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, Threadsync.WG.ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, Threadsync.WG.ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.WG

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578.WG

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = Threadsync.WG.ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, Threadsync.WG.ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Ev := event
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, Threadsync.WG.ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, Threadsync.WG.ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, Threadsync.WG.ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, Threadsync.WG.ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578.WG

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.WG

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = Threadsync.WG.ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, Threadsync.WG.ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Ev := event
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, Threadsync.WG.ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, Threadsync.WG.ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, Threadsync.WG.ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, Threadsync.WG.ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.WG

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e.WG

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexCode.mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = Threadsync.WG.ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, Threadsync.WG.ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Ev := event
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, Threadsync.WG.ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, Threadsync.WG.ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, Threadsync.WG.ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, Threadsync.WG.ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e.WG
