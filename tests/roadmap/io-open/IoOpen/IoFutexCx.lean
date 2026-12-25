import IoOpen.IoFutexSpec
import Proofs.Shared.MutexCounter.IoCode
import ZigLean.Conc.RunResult

/-!
# What the futex-slot contract excludes, and why `MutexImpl` has an environment

`runP lk ul` is `mutexCounter` over any mutex functions, run from the empty memory by the schedule
`orc`. For every `MutexImpl` whose environment the empty memory has (so for every one that asks for
nothing) such a run ends in no error (`not_error`).

* **A futex that breaks the contract has no proof** (`lost_not_impl`, `lost_no_slots`): the hand
  wait with a wake that wakes nobody. Its run deadlocks (`lost_deadlocks`), so no `IoFutexImpl` has
  these operations, and no environment whose slots do this meets `IoFutexImpl.Slots`.
* **std's `Io.Mutex` needs its environment.** `IoFutexSpec.ioMutex` is the translated `Io.Mutex` as
  a `MutexImpl`, with the environment that the `Io`'s two futex slots hold functions that meet the
  contract. A memory without the vtable does not have it (`empty_no_env`: the empty memory, at every
  `Io`; `null_no_env`: every memory, at the null vtable), and there the code is illegal
  (`bad_illegal`). So the empty memory has the environment of no `MutexImpl` with this code, and
  none asks for nothing (`needs_env`).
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

/-- `mutexCounter` over a mutex implementation whose environment the empty memory has ends in no
error, on any schedule. -/
theorem not_error (M : MutexImpl Tgt) (hM : M.c = 2)
    (hE : (Mem.ofGlobals .fresh []).Knows (M.env ⟨⟩)) {e : Error}
    (he : e ≠ .stackOverflow) (o : Nat → Nat) (fuel : Nat) :
    Witness.errOf (runP M.lock M.unlock o fuel) ≠ some e := fun h =>
  (counterOf M hM).run_safe ⟨.any, .available⟩ rfl (gs := []) (by decide) ⟨⟩ hE he
    (Witness.errOf_eq_some.mp h)

attribute [local zig_run] mainP Counted.mainOf IoMutexCounterCode.tailOf dispatchP workP
  Counted.workOf loopP Counted.bodyOf kB lockN IoMutexCode.lockOf bodyN unlockN IoMutexCode.unlockOf

/-- The run with the lost wake: a worker sleeps, nobody wakes it, main joins it. -/
theorem lost_deadlocks : Witness.errOf (runP (lockN lost) (unlockN lost) orc 300) = some .deadlock := by
  unfold runP
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **No implementation of the contract has a wake that wakes nobody.** -/
theorem lost_not_impl (F : IoFutexImpl Tgt) : F.ops ≠ lost := fun h =>
  not_error (codeN F.ops).impl rfl .emp (by decide : Error.deadlock ≠ .stackOverflow) orc 300 (by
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
        funext fun _ => funext fun p => funext fun e => funext fun n => funext fun m =>
          (h.wait m .emp p e n).symm.trans (congrFun (congrFun (hw p e) n) m),
      show F.wake = fun _ _ _ => pure () from
        funext fun _ => funext fun p => funext fun c => funext fun n => funext fun m =>
          (h.wake m .emp p c n).symm.trans (congrFun (congrFun (hk p c) n) m)]
    rfl)

/-- The run at the null vtable: the first contended lock reads the slot. -/
theorem bad_illegal : letI := Ext.closed
    Witness.errOf (runP (fun p _ => Io_Mutex_lockUncancelable p ioBad)
      (fun p _ => Io_Mutex_unlock p ioBad) orc 300) = some .illegal := by
  unfold runP
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **std's translated `Io.Mutex` asks for something** (module doc): no `MutexImpl` whose
environment the empty memory has is this code, not even at one `Io` (the null vtable's). -/
theorem needs_env : letI := Ext.closed
    ¬ ∃ M : MutexImpl Tgt, (Mem.ofGlobals .fresh []).Knows (M.env ⟨⟩) ∧ M.c = 2 ∧
      (M.lock = fun p _ => Io_Mutex_lockUncancelable p ioBad) ∧
      M.unlock = fun p _ => Io_Mutex_unlock p ioBad := by
  rintro ⟨M, hE, hc, hl, hu⟩
  exact not_error M hc hE (by decide : Error.illegal ≠ .stackOverflow) orc 300
    (by rw [hl, hu]; exact bad_illegal)

/-- What a memory with `ioMutex`'s environment has: a block at the vtable. -/
theorem env_block [Ext] {F : IoFutexImpl Tgt} {v : IoFutex.Io} {m : Mem}
    (h : m.Knows ((ioMutex F).env v)) :
    ∃ b blk, v.vtable.block = some b ∧ m.blocks[b]? = some blk := by
  obtain ⟨r, ⟨fw, fk, V, -, h⟩, hr⟩ := h
  have hk' : m.Knows (V ⋆ (slots v).Known fw fk) := ⟨r, h, hr⟩
  have hk := hk'.right
  obtain ⟨b, blk, bs, hb, hblk, -⟩ :=
    Mem.Knows.const (p := (slots v).vt.add 104) (a := 8) (v := fw) (by decide) hk.left.right.left
  exact ⟨b, blk, hb, hblk⟩

/-- **The empty memory does not have the environment**, at any `Io`. -/
theorem empty_no_env [Ext] (F : IoFutexImpl Tgt) (v : IoFutex.Io) (σ : Placement) :
    ¬ (Mem.ofGlobals σ []).Knows ((ioMutex F).env v) := fun h => by
  obtain ⟨b, blk, -, hb⟩ := env_block h
  exact absurd (show (#[] : Array Block)[b]? = some blk from hb) (by simp)

/-- **No memory has the environment at the null vtable.** -/
theorem null_no_env [Ext] (F : IoFutexImpl Tgt) (m : Mem) :
    ¬ m.Knows ((ioMutex F).env ioBad) := fun h => by
  obtain ⟨b, -, hb, -⟩ := env_block h
  cases hb

end IoOpen.IoFutexCx
