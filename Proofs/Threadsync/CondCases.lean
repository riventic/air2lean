import Proofs.Threadsync.MutexCases
import Proofs.Threadsync.CondCode

/-!
# `Thread.Condition`'s code in the Zig 0.14.1 threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadCondCode`
(`ZigLean/Sep/Full/ThreadCond.lean`), with its profile's own `Thread.Mutex`
(`Proofs/Threadsync/MutexCases.lean`, `mutex`) and `Thread.Futex.wake`. 0.14.1 differs from
0.15.2 (the public instance `Threadsync.condCode`, `Proofs/Threadsync/Cond.lean`) in the numbering
of `FutexImpl.wait`'s inner loop (`loop108`, `.br107`, `.rep108`) and in the payload unwraps after
a successful `Deadline.wait` and `FutexImpl.wait` (`pay`, `payW`). `Deadline.init(null)` reads this
case's `Thread.Futex.Deadline` (`dinit_eq`, as `Proofs/Threadsync/DeadlineInit.lean` for the public
translation). Each case's `cond` is the contract (`CondImpl`) from the generic proof
(`ThreadCondCode.impl`, `Proofs/Threadsync/CondCode.lean`) with Linux's wake at the epoch.
-/

open Zig Zig.Conc Zig.Full

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances source condition
/-- `Deadline.init(null)` in this profile returns `dl0`. -/
theorem dinit_eq [Zig.Os.HasEnv] :
    Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  have hb : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0)
      0 (none : Option (BitVec 64)) = Threadsync.dl0 := by decide +kernel
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, hb, Threadsync.dinit_timeout, liftM, monadLift,
    MonadLift.monadLift]
  rfl

/-- The futex code of this profile (`ThreadFutexCode`), which its `Thread.Condition` and
`Thread.ResetEvent` call. -/
def futexCode [Zig.Os.HasEnv] : ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, ThreadFutexCode.dwaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

/-- `Thread.Condition`'s code in this profile. -/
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
  istop := .br107
  irep := .rep108
  orep := .rep29
  iagain := Thread_Condition_FutexImpl_wait.again108
  oagain := Thread_Condition_FutexImpl_wait.again29
  inner := Thread_Condition_FutexImpl_wait.loop108
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop108, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay x := callRC (unwrapPayload x)
  pay_ok := rfl
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW x := callRC (unwrapPayload x)
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- **`Thread.Condition` is a condition** (`CondImpl`) in this profile, with its `Thread.Mutex`
(`mutex`): the generic proof (`ThreadCondCode.impl`) with Linux's wake at the epoch
(`LinuxWakeCode.epWake_wp` at this profile's `linuxWake`). -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => linuxWake.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from condition
/-- `Deadline.init(null)` in this profile returns `dl0`. -/
theorem dinit_eq [Zig.Os.HasEnv] :
    Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  have hb : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0)
      0 (none : Option (BitVec 64)) = Threadsync.dl0 := by decide +kernel
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, hb, Threadsync.dinit_timeout, liftM, monadLift,
    MonadLift.monadLift]
  rfl

/-- The futex code of this profile (`ThreadFutexCode`), which its `Thread.Condition` and
`Thread.ResetEvent` call. -/
def futexCode [Zig.Os.HasEnv] : ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, ThreadFutexCode.dwaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

/-- `Thread.Condition`'s code in this profile. -/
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
  istop := .br107
  irep := .rep108
  orep := .rep29
  iagain := Thread_Condition_FutexImpl_wait.again108
  oagain := Thread_Condition_FutexImpl_wait.again29
  inner := Thread_Condition_FutexImpl_wait.loop108
  inner_eq _ _ := by
    simp only [Thread_Condition_FutexImpl_wait.loop108, ThreadCondCode.innerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  pay x := callRC (unwrapPayload x)
  pay_ok := rfl
  outer := Thread_Condition_FutexImpl_wait.loop29
  outer_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait.loop29, ThreadCondCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, by rfl, by rfl⟩
  fwait := Thread_Condition_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Condition_FutexImpl_wait, ThreadCondCode.fwaitOf, bind_assoc,
      pure_bind] <;> rfl, by rfl⟩
  σw := Thread_Condition_waitLocals
  Ew := Thread_Condition_waitExit
  wret := .ret
  payW x := callRC (unwrapPayload x)
  payW_ok := rfl
  wait := Thread_Condition_wait
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Condition_wait, ThreadCondCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩

/-- **`Thread.Condition` is a condition** (`CondImpl`) in this profile, with its `Thread.Mutex`
(`mutex`): the generic proof (`ThreadCondCode.impl`) with Linux's wake at the epoch
(`LinuxWakeCode.epWake_wp` at this profile's `linuxWake`). -/
def cond [Zig.Os.HasEnv] : CondImpl Tgt :=
  condCode.impl fun hC hcost => linuxWake.epWake_wp hC hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634
