import IoThreaded.Slots
import IoThreaded.Syscall
import ZigLean.Sep.Std.ThreadedFutex

/-!
# The macOS futex slots of `Io.Threaded` (0.16.0, 0.17.1) prove the contract `IoFutexImpl`

As `Linux.lean`, over `__ulock_wait2` and the `__ulock_wake` loop.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Futex

open IoThreaded.Slots

/-- The uncancelable wait registers no syscall: `Syscall.finish` does nothing. -/
theorem finish_none (s : Io_Threaded_Syscall) (h : s.thread = none) :
    Io_Threaded_Syscall_finish s = pure () := by
  unfold Io_Threaded_Syscall_finish
  rw [h]; rfl

/-- `c.darwin.E` of a negated code. 0.17.1 narrows it to the enum's `u16` first (`narrow`). -/
def errOf (narrow : Bool) (x : BitVec 32) : Zig.Result c_darwin_E := do
  if narrow then Zig.enumOf (c_darwin_E.ofInt? (Zig.val false (← Zig.intCast true false 16 x)))
  else Zig.enumOf (c_darwin_E.ofInt? (Zig.val true x))

/-- std's `switch` on the other errnos of a wait: every one of them returns. -/
def waitRest (_ _ : BitVec 32) (x : c_darwin_E) : ConcM Tgt (Except Zig.ErrName Unit) :=
  if x == c_darwin_E.TIMEDOUT then pure (.ok ())
  else do
    ConcM.liftMem (StateT.lift Io_Threaded_recoverableOsBugDetected)
    pure (.ok ())

/-- The untimed wait's code, from the version's `errOf`. -/
def waitOf (narrow : Bool) (h : ∀ p e, Io_Threaded_Thread_futexWaitInner p e true none =
    DarwinWaitCode.implOf (errOf narrow) c_darwin_E.INTR c_darwin_E.FAULT waitRest p e) :
    DarwinWaitCode Tgt where
  Er := c_darwin_E
  errOf := errOf narrow
  intr := c_darwin_E.INTR
  fault := c_darwin_E.FAULT
  err_intr := by cases narrow <;> rfl
  err_fault := by cases narrow <;> rfl
  impl p e timeout := Io_Threaded_Thread_futexWaitInner p e true timeout
  impl_eq := ⟨_, h⟩
  wait p e := Io_Threaded_Thread_futexWaitUncancelable p e none
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitUncancelable LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩

/-- The untimed waits of `Io.Threaded` are the macOS wait code, the cancelable one inside a syscall
registration. -/
theorem wait_code : ∃ narrow,
    (∀ p e, Io_Threaded_Thread_futexWaitInner p e true none =
      DarwinWaitCode.implOf (errOf narrow) c_darwin_E.INTR c_darwin_E.FAULT waitRest p e) ∧
    ∀ ns, ∃ rest,
      DarwinWaitCode.TimedOutOk (errOf narrow) c_darwin_E.INTR c_darwin_E.FAULT rest ∧
      ∀ p e, Io_Threaded_Thread_futexWait p e ns =
        DarwinWaitCode.sysOf Io_Threaded_Syscall_start Io_Threaded_Syscall_finish (errOf narrow)
          c_darwin_E.INTR c_darwin_E.FAULT rest ns p e := by
  first
  | refine ⟨true, fun _ _ => ?_, fun ns => ⟨fun _ => waitRest,
      ⟨c_darwin_E.TIMEDOUT, rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ => ?_⟩⟩
    · unfold Io_Threaded_Thread_futexWaitInner DarwinWaitCode.implOf errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
        finish_none]
      rfl
    · unfold Io_Threaded_Thread_futexWait Io_Threaded_Thread_futexWaitInner DarwinWaitCode.sysOf
        errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, Bool.false_eq_true, ↓reduceIte]
      refine bind_congr fun x => ?_
      cases x with
      | error => simp only [fsym_norm, pure_bind, StateT.run_bind, StateT.run_pure, unwrapErr]
      | ok =>
        -- the three timeouts: none, `0` nanoseconds (std passes `1`), more
        rcases ns with _ | d
        case' some => by_cases hd : d = 0
        all_goals
          simp only [*, DarwinWaitCode.timeoutOf, Option.isSome_none, Option.isSome_some, fsym_norm,
            bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get, StateT.run_pure,
            StateT.run_modify, Bool.false_eq_true, ↓reduceIte,
            Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64)]
          rfl
  | refine ⟨false, fun _ _ => ?_, fun ns => ⟨fun _ => waitRest,
      ⟨c_darwin_E.TIMEDOUT, rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ => ?_⟩⟩
    · unfold Io_Threaded_Thread_futexWaitInner DarwinWaitCode.implOf errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
        finish_none]
      rfl
    · unfold Io_Threaded_Thread_futexWait Io_Threaded_Thread_futexWaitInner DarwinWaitCode.sysOf
        errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, Bool.false_eq_true, ↓reduceIte]
      refine bind_congr fun x => ?_
      cases x with
      | error => simp only [fsym_norm, pure_bind, StateT.run_bind, StateT.run_pure, unwrapErr]
      | ok =>
        -- the three timeouts: none, `0` nanoseconds (std passes `1`), more
        rcases ns with _ | d
        case' some => by_cases hd : d = 0
        all_goals
          simp only [*, DarwinWaitCode.timeoutOf, Option.isSome_none, Option.isSome_some, fsym_norm,
            bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get, StateT.run_pure,
            StateT.run_modify, Bool.false_eq_true, ↓reduceIte,
            Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64)]
          rfl

/-- `UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = all }` as the `u32` the kernel
reads. -/
theorem ul_bits (all : Bool) :
    Zig.Packed.toBits
      (⟨c_darwin_UL_Op.COMPARE_AND_WAIT, all, false, 0, false, false, false, 0, true, 0⟩ :
        c_darwin_UL) = DarwinWakeCode.ulOp all := by
  cases all <;> decide

/-- std's `switch` on the errno of a wake: done at `ENOENT`, again at `EINTR` and `ECANCELED`. -/
def wakeSwitch (e : c_darwin_E) :
    Zig.CM Tgt Io_Threaded_Thread_futexWakeLocals Io_Threaded_Thread_futexWakeExit :=
  if e == c_darwin_E.FAULT then throw .unreachable
  else if e == c_darwin_E.NOENT then pure .ret
  else if e == c_darwin_E.ALREADY then throw .unreachable
  else if e == c_darwin_E.INTR || e == c_darwin_E.CANCELED then pure .rep29
  else throw .unreachable

/-- The wake's code, from the version's `errOf`. `Io.Threaded`'s wake asserts `c ≠ 0`;
`Io.futexWake` returns at once for `0`. -/
def wakeOf (narrow : Bool) (h : ∀ p, Io_Threaded_Thread_futexWake.loop29 p =
    DarwinWakeCode.bodyOf (errOf narrow) wakeSwitch .ret (fun s => Zig.Packed.toBits s.local6) p) :
    DarwinWakeCode Tgt where
  σ := Io_Threaded_Thread_futexWakeLocals
  E := Io_Threaded_Thread_futexWakeExit
  ret := .ret
  rep := .rep29
  again := Io_Threaded_Thread_futexWake.again29
  fin e := match e with
    | .ret => pure ()
    | _ => throw .panic
  Er := c_darwin_E
  errOf := errOf narrow
  sw := wakeSwitch
  intr := c_darwin_E.INTR
  noent := c_darwin_E.NOENT
  err_intr := by cases narrow <;> rfl
  err_noent := by cases narrow <;> rfl
  opOf s := Zig.Packed.toBits s.local6
  pre c s := { s with local6 :=
    ⟨c_darwin_UL_Op.COMPARE_AND_WAIT, Zig.gt false c (1 : BitVec 32), false, 0, false, false, false,
      0, true, 0⟩ }
  op_pre _ _ := ul_bits _
  body := Io_Threaded_Thread_futexWake.loop29
  body_eq := h
  impl := Io_Threaded_Thread_futexWake
  impl_eq p c hc := by
    have hc' : (c != (0 : BitVec 32)) = true := bne_iff_ne.mpr hc
    simp only [Io_Threaded_Thread_futexWake, DarwinWakeCode.implOf, hc', pure_bind] <;> rfl
  wake := LinuxWakeCode.wakeOf Io_Threaded_Thread_futexWake
  wake_eq _ _ := rfl

/-- The loop of `Io.Threaded`'s wake is the macOS wake code. -/
theorem wake_code : ∃ narrow, ∀ p, Io_Threaded_Thread_futexWake.loop29 p =
    DarwinWakeCode.bodyOf (errOf narrow) wakeSwitch .ret
      (fun s => Zig.Packed.toBits s.local6) p := by
  first
  | refine ⟨true, fun _ => StateT.ext fun _ => ?_⟩
    simp only [Io_Threaded_Thread_futexWake.loop29, DarwinWakeCode.bodyOf, errOf, wakeSwitch,
      fsym_norm, StateT.run_bind, StateT.run_get, StateT.run_pure, bind_assoc, pure_bind,
      Norm.ite_bind, ↓reduceIte]
    done
  | refine ⟨false, fun _ => ?_⟩
    simp only [Io_Threaded_Thread_futexWake.loop29, DarwinWakeCode.bodyOf, errOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl

/-- The futex code of the translated `Io.Threaded`. -/
noncomputable def code : ThreadedFutexCode Tgt where
  sys := Syscall.code
  waitCode := .darwin (waitOf _ wait_code.choose_spec.1)
  cancelCode := .darwin (waitOf _ wait_code.choose_spec.1)
    (fun ns p e => Io_Threaded_Thread_futexWait p e ns) wait_code.choose_spec.2
  wakeCode := .darwin (wakeOf _ wake_code.choose_spec)

/-- **The translated futex slots of `Io.Threaded` are an implementation of the contract.** -/
noncomputable def futex : IoFutexImpl Tgt := code.impl

theorem futex_wait (io : Zig.Io) (p : Ptr) (e : BitVec 32) :
    futex.wait io p e = Io_Threaded_Thread_futexWaitUncancelable p e none := rfl

theorem futex_waitCancelable (io : Zig.Io) (p : Ptr) (e : BitVec 32) :
    futex.waitCancelable io p e = Io_Threaded_Thread_futexWait p e none := rfl

theorem futex_wake (io : Zig.Io) (p : Ptr) (c : BitVec 32) :
    futex.wake io p c = Io_Threaded_Thread_futexWake p c := rfl

/-- Why the contract's wake asks for a caller part (`IoFutexImpl.wakePre`): the wake is a loop that
ticks, and the empty part cannot pay a tick. -/
theorem empty_part_does_not_pay (t : ThreadId) : ¬ payUnmetered t rnil := by
  unfold payUnmetered; decide

end IoThreaded.Futex
