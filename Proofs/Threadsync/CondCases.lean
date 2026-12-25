import Proofs.Threadsync.MutexCases
import Proofs.Threadsync.DeadlineInitCases
import Proofs.Threadsync.CondCode

/-!
# `Thread.Condition`'s code in the threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadCondCode`
(`ZigLean/Sep/Std/ThreadCond.lean`), with its profile's own `Thread.Mutex`
(`Proofs/Threadsync/MutexCases.lean`, `mutex`) and `Thread.Futex.wake`. 0.14.1 differs from
0.15.2 (the public instance `Threadsync.condCode`, `Proofs/Threadsync/Cond.lean`) in the numbering
of `FutexImpl.wait`'s inner loop (`loop108`, `.br107`, `.rep108`) and in the payload unwraps after
a successful `Deadline.wait` and `FutexImpl.wait` (`pay`, `payW`). So the 0.14.1 Linux case owns
only those two fields: the rest of its block is the public one over its translation, which
`scripts/gen-integrity.py` regenerates and checks (`CASE_VARIANTS`); the 0.14.1 aarch64 case takes
that block. `Deadline.init(null)` reads this
case's `Thread.Futex.Deadline` (`dinit_eq`, as `Proofs/Threadsync/DeadlineInit.lean` for the public
translation). Each case's `cond` is the contract (`CondImpl`) from the generic proof
(`ThreadCondCode.impl`, `Proofs/Threadsync/CondCode.lean`) with its OS's wake at the epoch
(`Futex.wakeCode.epWake_wp`: Linux's `LinuxWakeCode`, or the macOS case's `DarwinWakeCode`, whose
mutex is `DarwinMutexCode`).
-/

open Zig Zig.Conc

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances source condition
/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Std/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  toThreadFutexCode := futexCode
  M := mutex
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  tdone := .ret (.error "Timeout")
  istop := .br107
  irep := .rep108
  orep := .rep29
  tstop := .br45
  tirep := .rep46
  trep := .rep43
  iagain := Thread_Condition_FutexImpl_wait.again108
  oagain := Thread_Condition_FutexImpl_wait.again29
  tiagain := Thread_Condition_FutexImpl_wait.again46
  tagain := Thread_Condition_FutexImpl_wait.again43
  inner := Thread_Condition_FutexImpl_wait.loop108
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop108, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay x := callRC (unwrapPayload x)
  pay_ok := rfl
  tinner := Thread_Condition_FutexImpl_wait.loop46
  tinner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop46, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  tbody p q := Thread_Condition_FutexImpl_wait.loop43 p q "Timeout"
  tbody_eq := ⟨_, fun _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop43, ThreadCondCode.tbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ _ => by
    simp only [ThreadCondCode.leaveOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ => by rfl⟩
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl, fun _ _ _ => by
    have h {σ : Type} (e) : (callRC (unwrapErr (.error e : Except ErrName Unit)) : CM Tgt σ _) =
      pure e := rfl
    simp only [h, pure_bind, beq_self_eq_true, ↓reduceIte] <;> rfl,
    fun _ _ => by rfl, fun _ _ => by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW x := callRC (unwrapPayload x)
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- The signaller uses the OS-specific epoch wake proof of the translated futex code. -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.wakeCode.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from condition
/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Std/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  toThreadFutexCode := futexCode
  M := mutex
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  tdone := .ret (.error "Timeout")
  istop := .br107
  irep := .rep108
  orep := .rep29
  tstop := .br45
  tirep := .rep46
  trep := .rep43
  iagain := Thread_Condition_FutexImpl_wait.again108
  oagain := Thread_Condition_FutexImpl_wait.again29
  tiagain := Thread_Condition_FutexImpl_wait.again46
  tagain := Thread_Condition_FutexImpl_wait.again43
  inner := Thread_Condition_FutexImpl_wait.loop108
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop108, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay x := callRC (unwrapPayload x)
  pay_ok := rfl
  tinner := Thread_Condition_FutexImpl_wait.loop46
  tinner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop46, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  tbody p q := Thread_Condition_FutexImpl_wait.loop43 p q "Timeout"
  tbody_eq := ⟨_, fun _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop43, ThreadCondCode.tbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ _ => by
    simp only [ThreadCondCode.leaveOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ => by rfl⟩
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl, fun _ _ _ => by
    have h {σ : Type} (e) : (callRC (unwrapErr (.error e : Except ErrName Unit)) : CM Tgt σ _) =
      pure e := rfl
    simp only [h, pure_bind, beq_self_eq_true, ↓reduceIte] <;> rfl,
    fun _ _ => by rfl, fun _ _ => by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW x := callRC (unwrapPayload x)
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- The signaller uses the OS-specific epoch wake proof of the translated futex code. -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.wakeCode.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances from publicCondition
/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Std/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  toThreadFutexCode := futexCode
  M := mutex
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  tdone := .ret (.error "Timeout")
  istop := .br106
  irep := .rep107
  orep := .rep29
  tstop := .br44
  tirep := .rep45
  trep := .rep42
  iagain := Thread_Condition_FutexImpl_wait.again107
  oagain := Thread_Condition_FutexImpl_wait.again29
  tiagain := Thread_Condition_FutexImpl_wait.again45
  tagain := Thread_Condition_FutexImpl_wait.again42
  inner := Thread_Condition_FutexImpl_wait.loop107
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop107, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay _ := pure ()
  pay_ok := rfl
  tinner := Thread_Condition_FutexImpl_wait.loop45
  tinner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop45, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  tbody p q := Thread_Condition_FutexImpl_wait.loop42 p q "Timeout"
  tbody_eq := ⟨_, fun _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop42, ThreadCondCode.tbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ _ => by
    simp only [ThreadCondCode.leaveOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ => by rfl⟩
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl, fun _ _ _ => by
    have h {σ : Type} (e) : (callRC (unwrapErr (.error e : Except ErrName Unit)) : CM Tgt σ _) =
      pure e := rfl
    simp only [h, pure_bind, beq_self_eq_true, ↓reduceIte] <;> rfl,
    fun _ _ => by rfl, fun _ _ => by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW _ := pure ()
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- The signaller uses the OS-specific epoch wake proof of the translated futex code. -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.wakeCode.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances from publicCondition
/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Std/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  toThreadFutexCode := futexCode
  M := mutex
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  tdone := .ret (.error "Timeout")
  istop := .br106
  irep := .rep107
  orep := .rep29
  tstop := .br44
  tirep := .rep45
  trep := .rep42
  iagain := Thread_Condition_FutexImpl_wait.again107
  oagain := Thread_Condition_FutexImpl_wait.again29
  tiagain := Thread_Condition_FutexImpl_wait.again45
  tagain := Thread_Condition_FutexImpl_wait.again42
  inner := Thread_Condition_FutexImpl_wait.loop107
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop107, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay _ := pure ()
  pay_ok := rfl
  tinner := Thread_Condition_FutexImpl_wait.loop45
  tinner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop45, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  tbody p q := Thread_Condition_FutexImpl_wait.loop42 p q "Timeout"
  tbody_eq := ⟨_, fun _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop42, ThreadCondCode.tbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ _ => by
    simp only [ThreadCondCode.leaveOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ => by rfl⟩
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl, fun _ _ _ => by
    have h {σ : Type} (e) : (callRC (unwrapErr (.error e : Except ErrName Unit)) : CM Tgt σ _) =
      pure e := rfl
    simp only [h, pure_bind, beq_self_eq_true, ↓reduceIte] <;> rfl,
    fun _ _ => by rfl, fun _ _ => by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW _ := pure ()
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- The signaller uses the OS-specific epoch wake proof of the translated futex code. -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.wakeCode.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances from publicCondition
/-- `Thread.Condition`'s code in this program's translation (`ThreadCondCode`,
`ZigLean/Sep/Std/ThreadCond.lean`): its names and the equations of its functions. -/
def condCode [Zig.Os.HasEnv] : ThreadCondCode Tgt where
  toThreadFutexCode := futexCode
  M := mutex
  σs := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals
  Es := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit
  sst := Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals.state
  ssetSt s v := { s with state := v }
  sret := .ret
  srep := .rep9
  sagain := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9
  sbody := Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9
  sbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9,
      ThreadCondCode.w1bodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeOne := Thread_Condition_FutexImpl_wake__anon_b3c587c57789
  wakeOne_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_b3c587c57789, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_Condition_signalLocals, E := Thread_Condition_signalExit, ret := .ret,
          fin := fun | .ret => pure () }
  signal := Thread_Condition_signal
  signal_eq _ := by
    simp only [Thread_Condition_signal, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals
  Eb := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit
  bst := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals.state
  bsetSt s v := { s with state := v }
  bret := .ret
  brep := .rep9
  bagain := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9
  bbody := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9
  bbody_eq _ := by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9,
      ThreadCondCode.wAbodyOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl
  wakeAll := Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6
  wakeAll_eq := ⟨_, fun _ => by
    simp only [Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6, ThreadCondCode.wentryOf,
      bind_assoc, pure_bind] <;> rfl, by rfl⟩
  FB := { σ := Thread_Condition_broadcastLocals, E := Thread_Condition_broadcastExit,
          ret := .ret, fin := fun | .ret => pure () }
  broadcast := Thread_Condition_broadcast
  broadcast_eq _ := by
    simp only [Thread_Condition_broadcast, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_Condition_FutexImpl_waitLocals
  E := Thread_Condition_FutexImpl_waitExit
  ep := Thread_Condition_FutexImpl_waitLocals.epoch
  st := Thread_Condition_FutexImpl_waitLocals.state
  fd := Thread_Condition_FutexImpl_waitLocals.futex_deadline
  setEp s v := { s with epoch := v }
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  done := .ret (.ok ())
  tdone := .ret (.error "Timeout")
  istop := .br106
  irep := .rep107
  orep := .rep29
  tstop := .br44
  tirep := .rep45
  trep := .rep42
  iagain := Thread_Condition_FutexImpl_wait.again107
  oagain := Thread_Condition_FutexImpl_wait.again29
  tiagain := Thread_Condition_FutexImpl_wait.again45
  tagain := Thread_Condition_FutexImpl_wait.again42
  inner := Thread_Condition_FutexImpl_wait.loop107
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop107, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay _ := pure ()
  pay_ok := rfl
  tinner := Thread_Condition_FutexImpl_wait.loop45
  tinner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop45, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  tbody p q := Thread_Condition_FutexImpl_wait.loop42 p q "Timeout"
  tbody_eq := ⟨_, fun _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop42, ThreadCondCode.tbodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ _ => by
    simp only [ThreadCondCode.leaveOf, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ => by rfl⟩
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl, fun _ _ _ => by
    have h {σ : Type} (e) : (callRC (unwrapErr (.error e : Except ErrName Unit)) : CM Tgt σ _) =
      pure e := rfl
    simp only [h, pure_bind, beq_self_eq_true, ↓reduceIte] <;> rfl,
    fun _ _ => by rfl, fun _ _ => by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW _ := pure ()
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- The signaller uses the OS-specific epoch wake proof of the translated futex code. -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => Futex.wakeCode.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e
