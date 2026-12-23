import ZigLean.Witness
import ZigLean.Conc.RunResult
import Proofs.Threadsync.WaitGroup.Code
import Proofs.Threadsync.EventCases
import Proofs.Threadsync.MutexCases

/-!
# `threadsync.waitGroup` in the threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadWaitGroupCode`
(`Proofs/Threadsync/WaitGroup/Code.lean`), with its profile's `Thread.Mutex` and
`Thread.ResetEvent` contracts and `debug.assert` (`mutex`, `event`, `futexCode`:
`Proofs/Threadsync/MutexCases.lean`, `EventCases.lean`, `DeadlineInitCases.lean`). Each
profile checks the public equations, result, safety and completion theorems against its own
generated code. Edit the marked declarations in WaitGroup.lean and regenerate with
`python3 scripts/gen-integrity.py write-instances`.
-/

open Zig Zig.Conc

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.WG

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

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

/-- `Thread.WaitGroup`'s generated code is `ThreadGroupCode`'s, over the program's
`Thread.ResetEvent`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := event
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-- **`Thread.WaitGroup` keeps the wait-group contract**, for every protocol. -/
def waitGroupImpl [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Wg := waitGroupImpl
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`): the group's state word
  -- and event word, the mutex's word (each inside its one-field structs), then the counter
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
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
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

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

/-- `Thread.WaitGroup`'s generated code is `ThreadGroupCode`'s, over the program's
`Thread.ResetEvent`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := event
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-- **`Thread.WaitGroup` keeps the wait-group contract**, for every protocol. -/
def waitGroupImpl [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Wg := waitGroupImpl
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`): the group's state word
  -- and event word, the mutex's word (each inside its one-field structs), then the counter
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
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
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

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

/-- `Thread.WaitGroup`'s generated code is `ThreadGroupCode`'s, over the program's
`Thread.ResetEvent`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := event
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-- **`Thread.WaitGroup` keeps the wait-group contract**, for every protocol. -/
def waitGroupImpl [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Wg := waitGroupImpl
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`): the group's state word
  -- and event word, the mutex's word (each inside its one-field structs), then the counter
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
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
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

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

/-- `Thread.WaitGroup`'s generated code is `ThreadGroupCode`'s, over the program's
`Thread.ResetEvent`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := event
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-- **`Thread.WaitGroup` keeps the wait-group contract**, for every protocol. -/
def waitGroupImpl [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Wg := waitGroupImpl
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`): the group's state word
  -- and event word, the mutex's word (each inside its one-field structs), then the counter
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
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
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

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

/-- `Thread.WaitGroup`'s generated code is `ThreadGroupCode`'s, over the program's
`Thread.ResetEvent`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := event
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-- **`Thread.WaitGroup` keeps the wait-group contract**, for every protocol. -/
def waitGroupImpl [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- `waitGroup`'s generated code is `Threadsync.WG.ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : Threadsync.WG.ThreadWaitGroupCode Tgt where
  M := mutex
  Wg := waitGroupImpl
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`): the group's state word
  -- and event word, the mutex's word (each inside its one-field structs), then the counter
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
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
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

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
