import IoOpen.IoFutexSpec
import Proofs.Shared.MutexCounter.IoCode
import ZigLean.Conc.RunResult

/-!
# What the futex-slot contract excludes, and what `MutexImpl` cannot express

`runP lk ul` is `mutexCounter` over any mutex functions, run from the empty memory by the schedule
`orc`. For every `MutexImpl` such a run ends in no error (`not_error`).

* **A futex that breaks the contract has no proof** (`lost_not_impl`, `lost_no_slots`): the hand
  wait with a wake that wakes nobody. Its run deadlocks (`lost_deadlocks`), so no `IoFutexImpl` has
  these operations, and no environment whose slots do this meets `IoFutexImpl.Slots`.
* **`MutexImpl` has no room for the vtable** (`no_mutexImpl`): its rules hold for every protocol, so
  also for one whose memory has no vtable. std's translated `Io.Mutex` with such an `Io` is illegal
  (`bad_illegal`: the null vtable), so it is no `MutexImpl`, though `IoFutexSpec.lock_spec` and
  `unlock_spec` prove it for a caller that knows the slots. The clients of `MutexImpl` therefore
  cannot take the translated `Io` before the contract names what its callers know (ledger
  `io-open-interface`).
-/

namespace IoOpen.IoFutexCx

open Zig Zig.Conc Zig.MutexCounter IoOpen.IoFutex IoOpen.IoFutexSpec

section Prog
variable (lk ul : Ptr → Zig.Io → ConcM Tgt Unit)

/-- The generated match on the block exit of `work`'s loop. -/
def kB (i : BitVec 64) : workExit → CM Tgt workLocals workExit
  | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
  | e => pure e

/-- `work`'s loop. -/
def loopP (p : Ptr) : CM Tgt workLocals workExit :=
  Counted.bodyOf lk ul 16 20 (·.local1) .br6 .br3 kB p

/-- `work`. -/
def workP (p : Ptr) : ConcM Tgt Unit :=
  Counted.workOf (fun (s : workLocals) v => { s with local1 := v }) (loopP lk ul) work.again4
    (fun | .br3 => pure .ret | e => pure e) (fun | .ret => pure () | _ => throw .panic) p

/-- The program's thread dispatch. -/
def dispatchP : Tgt → ConcM Tgt Unit
  | .work p => (fun _ => ()) <$> workP lk ul p

/-- `mutexCounter`. -/
def mainP (io : Zig.Io) : ConcM Tgt (Except ErrName (BitVec 32)) :=
  Counted.mainOf 24 16 20 4 Tgt.work (0 : BitVec 32) mutexCounterExit.ret
    (IoMutexCounterCode.tailOf (workP lk ul) mutexCounterExit.ret)
    (fun | .ret v => pure v) (fun p => { (default : mutexCounterLocals) with c := p }) (·.c) io

/-- A run from the empty memory. -/
def runP (o : Nat → Nat) (fuel : Nat) :=
  (Sched.run ⟨.any, .available⟩ (dispatchP lk ul) fuel o (mainP lk ul ⟨⟩) (Mem.ofGlobals .fresh []))

end Prog

/-- `mutexCounter`'s normal form over any mutex implementation. -/
def counterOf (M : MutexImpl Tgt) (hM : M.c = 2) : IoMutexCounterCode Tgt where
  M := M
  hM := hM
  μ := BitVec 32
  zM := 0
  zM_bytes := rfl
  W := {
    σ := workLocals
    cnt := (·.local1)
    setCnt s v := { s with local1 := v }
    E := workExit
    ret := .ret
    mid := .br6
    stop := .br3
    rep := .rep4
    again := work.again4
    kB := kB
    body := loopP M.lock M.unlock
    body_eq _ := rfl
    kW := fun | .br3 => pure .ret | e => pure e
    fin := fun | .ret => pure () | _ => throw .panic
    work := workP M.lock M.unlock
    work_eq _ := rfl }
  sw := Tgt.work
  workOf | .work p => some p
  dispatch := dispatchP M.lock M.unlock
  Mn := {
    σ := mutexCounterLocals
    init p := { (default : mutexCounterLocals) with c := p }
    cOf := (·.c)
    E := mutexCounterExit
    ret := .ret
    fin := fun | .ret v => pure v
    main := mainP M.lock M.unlock
    main_eq _ := rfl }

section Std
variable (O : IoFutexOps Tgt)

/-- `lockUncancelable`'s loop body. -/
def bodyN (p : Ptr) (io : Zig.Io) : CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit :=
  IoMutexCode.bodyOf O ioMutexS .rep23 .br22 p io

/-- `lockUncancelable`. -/
def lockN (p : Ptr) (io : Zig.Io) : ConcM Tgt Unit :=
  IoMutexCode.lockOf O ioMutexS (bodyN O) Io_Mutex_lockUncancelable.again23 .ret
    (fun | .br22 => pure .ret | e => pure e) (fun | .ret => pure () | _ => throw .panic) p io

/-- `unlock`. -/
def unlockN (p : Ptr) (io : Zig.Io) : ConcM Tgt Unit :=
  IoMutexCode.unlockOf (μ := Io_Mutex_unlockLocals) (ν := Io_Mutex_unlockExit) ioMutexS
    (fun p io => fun
      | .unlocked => throw .unreachable
      | .locked_once => pure .br7
      | .contended => do O.wakeC io p (1 : BitVec 32); pure .br7)
    (fun | .br7 => pure .ret | e => pure e) (fun | .ret => pure () | _ => throw .panic) p io

/-- `Io.Mutex`'s normal form over any futex operations. -/
def codeN : IoMutexCode Tgt O where
  S := Io_Mutex_State
  st := ioMutexS
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := bodyN O
  body_eq _ _ := rfl
  lock := lockN O
  lock_eq := ⟨_, _, fun _ _ => rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := unlockN O
  unlock_eq := ⟨_, _, _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

end Std

/-- The hand wait with a wake that wakes nobody. -/
def lost : IoFutexOps Tgt := ⟨IoFutexImpl.hand.wait, fun _ _ _ => pure ()⟩

/-- An `Io` whose vtable pointer is null. -/
def ioBad : IoFutex.Io := ⟨none, ⟨none, 0⟩⟩

/-- The schedule of the runs: the oracle's picks are the bits of 6. -/
def orc (n : Nat) : Nat := (6 >>> n) % 2

/-- `mutexCounter` over a mutex implementation ends in no error, on any schedule. -/
theorem not_error (M : MutexImpl Tgt) (hM : M.c = 2) {e : Error} (he : e ≠ .stackOverflow)
    (o : Nat → Nat) (fuel : Nat) : Witness.errOf (runP M.lock M.unlock o fuel) ≠ some e := fun h =>
  (counterOf M hM).run_safe ⟨.any, .available⟩ rfl ⟨⟩ he (Witness.errOf_eq_some.mp h)

attribute [local zig_run] mainP Counted.mainOf IoMutexCounterCode.tailOf dispatchP workP
  Counted.workOf loopP Counted.bodyOf kB lockN IoMutexCode.lockOf bodyN unlockN IoMutexCode.unlockOf

/-- The run with the lost wake: a worker sleeps, nobody wakes it, main joins it. -/
theorem lost_deadlocks : Witness.errOf (runP (lockN lost) (unlockN lost) orc 300) = some .deadlock := by
  unfold runP
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **No implementation of the contract has a wake that wakes nobody.** -/
theorem lost_not_impl (F : IoFutexImpl Tgt) : F.ops ≠ lost := fun h =>
  not_error (codeN F.ops).impl rfl (by decide : Error.deadlock ≠ .stackOverflow) orc 300 (by
    show Witness.errOf (runP (lockN F.ops) (unlockN F.ops) orc 300) = _
    rw [h]; exact lost_deadlocks)

/-- **No contract covers slots whose wake does nothing**: an environment that waits as the hand
model and wakes nobody meets no `F.Slots`. -/
theorem lost_no_slots (F : IoFutexImpl Tgt) (S : IoFutexSlots Tgt) (fw fk : Ptr)
    (hw : ∀ p e, S.call fw (S.ud, p, e) = IoFutexImpl.hand.wait ⟨⟩ p e)
    (hk : ∀ p c, S.call fk (S.ud, p, c) = pure ()) : ¬ F.Slots S fw fk := fun h =>
  lost_not_impl F (by
    show IoFutexOps.mk F.wait F.wake = _
    rw [show F.wait = IoFutexImpl.hand.wait from
        funext fun _ => funext fun p => funext fun e => (h.wait p e).symm.trans (hw p e),
      show F.wake = fun _ _ _ => pure () from
        funext fun _ => funext fun p => funext fun c => (h.wake p c).symm.trans (hk p c)]
    rfl)

/-- The run at the null vtable: the first contended lock reads the slot. -/
theorem bad_illegal : letI := Ext.closed
    Witness.errOf (runP (fun p _ => Io_Mutex_lockUncancelable p ioBad)
      (fun p _ => Io_Mutex_unlock p ioBad) orc 300) = some .illegal := by
  unfold runP
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **std's translated `Io.Mutex` is no `MutexImpl` at every `Io`** (module doc): not at the null
vtable, with the contended value 2 of std's state. -/
theorem no_mutexImpl : letI := Ext.closed
    ¬ ∃ M : MutexImpl Tgt, M.c = 2 ∧ (M.lock = fun p _ => Io_Mutex_lockUncancelable p ioBad) ∧
      M.unlock = fun p _ => Io_Mutex_unlock p ioBad := by
  rintro ⟨M, hc, hl, hu⟩
  exact not_error M hc (by decide : Error.illegal ≠ .stackOverflow) orc 300
    (by rw [hl, hu]; exact bad_illegal)

end IoOpen.IoFutexCx
