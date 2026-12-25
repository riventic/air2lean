import IoOpen.IoFutexCx
import Proofs.Shared.MutexCounter.IoCode
import ZigLean.Conc.RunResult

/-!
# `mutexCounter` over std's translated `Io.Mutex` and every `std.Io`

`mutexCounter` of `examples/sync` under `--io-model translated`: two threads add 1 two times each
to a counter, under std's own `Io.Mutex`, whose futex calls go through the vtable of the program's
`Io`. The proof is `IoMutexCounterCode`'s (`Proofs/Shared/MutexCounter/IoCode.lean`), which holds
over every `MutexImpl`: `code` gives this translation's names and equations, with the mutex
`IoFutexSpec.ioMutex F`. It says nothing about the vtable. `ioMutex F`'s environment does, and the
program's start memory gives it:

* `mutexCounter_spec`, `mutexCounter_safe`: for **every implementation `F` of the futex contract**,
  every `Io` value and all globals whose memory has the environment `F.Env slots io`, every
  schedule gives 4, and none gives an error (no race, no deadlock, no illegal call, no panic).
* `env_of_global`: the environment from the globals themselves. A `const` global holds an
  `Io.VTable`, any value `vt` whose `futexWaitUncancelable` and `futexWake` meet `F`
  (`IoFutexImpl.Slots`); the other slots hold anything.

**One such program** is `handIo` with the vtable in global 0: `hand_env` has the environment for a
whole `Io.VTable` (`handVt`) and for its bytes up to the futex slots (`handGs`). One run from
`handGs`, in which the threads contend, is computed to its end (`hand_completes`).

**Mutants**, each a run that the kernel computes. By the same schedule the run without the vtable is
illegal (`no_vtable_illegal`: `mutexCounter_safe` needs its premise), and the run over a wake that
wakes nobody deadlocks (`lost_deadlocks`; so no implementation of the contract gives an environment
with that wake, `lost_no_env`). Without the lock the threads race on the counter (`no_lock_races`).
-/

namespace IoOpen.IoMutexCounter

open Zig Zig.Conc Zig.MutexCounter IoOpen.IoFutex IoOpen.IoFutexSpec

instance : LawfulEnc IoFutex.Io :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc Ptr)⟩) (by decide)
    fun _ => rfl

section Every

variable [Ext] (F : IoFutexImpl Tgt)

/-- `work`'s generated code: the counted loop between `Io.Mutex`'s `lock` and `unlock`. -/
def worker : Counted.Code Tgt (ioMutex F).lock (ioMutex F).unlock 16 20 where
  σ := workLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := workExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := work.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := work.loop4
  body_eq _ := by simp only [work.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := work
  work_eq _ := by simp only [work, Counted.workOf]; rfl

/-- `mutexCounter`'s generated code (`IoMutexCounterCode`). -/
def code : IoMutexCounterCode Tgt IoFutex.Io where
  M := ioMutex F
  hM := rfl
  μ := Io_Mutex
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zM_bytes := by decide +kernel
  W := worker F
  sw := Tgt.work
  workOf | .work p => some p
  dispatch := dispatch
  Mn := {
    σ := mutexCounterLocals
    init p := { (default : mutexCounterLocals) with c := p }
    cOf s := s.c
    E := mutexCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := mutexCounter
    main_eq _ := by
      simp only [mutexCounter, Counted.mainOf, IoMutexCounterCode.tailOf, pure_bind]; rfl }

/-! ## The results, for every implementation of the futex contract -/

variable {F} (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io : IoFutex.Io} (hE : (Mem.ofGlobals σ gs).Knows (F.Env slots io))

include henv hfit hE

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), for every
`Io` whose environment the start memory has. -/
theorem mutexCounter_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (mutexCounter io) (Mem.ofGlobals σ gs)).run =
      some (.ok (v, m))) : v = .ok 4 :=
  (code F).run_spec env henv hfit io hE h

/-- **No run of `mutexCounter` gives an error**, for every such `Io`. -/
theorem mutexCounter_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (mutexCounter io) (Mem.ofGlobals σ gs)).run ≠
      some (.error e) :=
  (code F).run_safe env henv hfit io hE he

end Every

/-! ## The environment from a vtable in a `const` global -/

set_option maxRecDepth 4000 in
/-- An `Io.VTable`'s bytes reach past its two futex slots, and hold them at 104 and 112. -/
theorem vtable_slots (vt : Io_VTable) : 120 ≤ (Enc.encode vt).size ∧
    Enc.decode ((Enc.encode vt).extract 104 (104 + Enc.size Ptr)) = pure vt.futexWaitUncancelable ∧
      Enc.decode ((Enc.encode vt).extract 112 (112 + Enc.size Ptr)) = pure vt.futexWake := by
  unfold instEncIo_VTable
  refine ⟨Nat.le_trans (by decide) (Nat.le_of_eq
      (@LawfulEnc.size_encode _ _ (Enc.record_lawful ?hl ?ho fun _ => rfl) vt).symm),
    Enc.record_field (α := Ptr) (v := vt) (i := 13) (o := 104) ?hl ?ho ?h1,
    Enc.record_field (α := Ptr) (v := vt) (i := 14) (o := 112) ?hl ?ho ?h2⟩
  case ho => decide +kernel
  case h1 | h2 => simp only [Enc.Parts.parts, List.getElem?_cons_succ, List.getElem?_cons_zero]
  repeat first | exact (inferInstance : LawfulEnc Ptr) | refine ⟨inferInstance, ?_⟩

/-- **A `const` global that holds an `Io.VTable` whose two futex functions meet the contract gives
the environment** to an `Io` with a pointer to it. -/
theorem env_of_global [Ext] {F : IoFutexImpl Tgt} {σ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} {j : Nat} {vt : Io_VTable} {ud : Option Ptr}
    (hj : gs[j]? = some (Enc.encode vt, 8, .constGlobal))
    {V : FAssn} (hF : F.Slots (slots ⟨ud, ⟨some j, 0⟩⟩) vt.futexWaitUncancelable vt.futexWake V)
    (hv : (Mem.ofGlobals σ gs).Knows V) :
    (Mem.ofGlobals σ gs).Knows (F.Env slots ⟨ud, ⟨some j, 0⟩⟩) := by
  obtain ⟨hs, hw, hk⟩ := vtable_slots vt
  generalize Enc.encode vt = bs at hj hs hw hk
  exact IoFutexImpl.Slots.env hF hv (IoFutexSlots.known_of_global (v := 0) hj (by decide)
    (by decide) rfl (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
    (show 0 + 104 + 8 ≤ _ by omega) (show 0 + 112 + 8 ≤ _ by omega) hw hk)

/-! ## One program -/

/-- The two futex functions of `handExt`. -/
def fw : Ptr := ⟨some 1000, 0⟩
def fk : Ptr := ⟨some 1001, 0⟩

/-- The `Io` whose vtable is global 0. -/
def handIo : IoFutex.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- A whole `Io.VTable` with these futex slots, in global 0. -/
def handVt : List (Array Byte × Nat × BlockKind) :=
  [(Enc.encode { (default : Io_VTable) with futexWaitUncancelable := fw, futexWake := fk }, 8,
    .constGlobal)]

/-- The bytes of such a vtable from its start to its futex slots, the only ones that the program
reads: few enough for the kernel to compute runs. -/
def handBytes : Array Byte := Array.replicate 104 Byte.undef ++ Enc.encode fw ++ Enc.encode fk

/-- The globals with these bytes. -/
def handGs : List (Array Byte × Nat × BlockKind) := [(handBytes, 8, .constGlobal)]

/-- The environment holds from both memories (so the premise of the results is satisfiable). -/
theorem hand_env (σ : Placement) : letI := handExt fw fk
    let E := (IoFutexImpl.hand : IoFutexImpl Tgt).Env slots handIo
    (Mem.ofGlobals σ handVt).Knows E ∧ (Mem.ofGlobals σ handGs).Knows E := by
  letI := handExt fw fk
  have hF := hand_slots fw fk (by decide) handIo
  have hw : handBytes.extract 104 112 = Enc.encode fw := by decide +kernel
  have hk : handBytes.extract 112 120 = Enc.encode fk := by decide +kernel
  exact ⟨env_of_global rfl hF .emp, hF.env .emp (IoFutexSlots.known_of_global (S := slots handIo)
    (v := 0) rfl (by decide) (by decide) rfl (show (0 + 104) % 8 = 0 by decide)
    (show (0 + 112) % 8 = 0 by decide) (by decide +kernel) (by decide +kernel)
    ((congrArg Enc.decode hw).trans (LawfulEnc.decode_encode _))
    ((congrArg Enc.decode hk).trans (LawfulEnc.decode_encode _)))⟩

/-- The run of `mutexCounter handIo` from the globals `gs` by the schedule `orc`. -/
def run [Ext] (gs : List (Array Byte × Nat × BlockKind)) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 IoFutexCx.orc (mutexCounter handIo)
    (Mem.ofGlobals .fresh gs)

/-- **A run to the end**: the counter is 4. The mutants below show that by this schedule the threads
contend, and that a sleeping thread needs the vtable's wake. -/
theorem hand_completes : letI := handExt fw fk; Witness.okVal (run handGs) = some 4 := by
  unfold run
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-! ## Mutants -/

/-- **Without the vtable** the same run is illegal: `mutexCounter_safe` needs its premise. -/
theorem no_vtable_illegal : letI := handExt fw fk;
    Witness.errOf (run []) = some .illegal := by
  unfold run
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- `handExt` with a wake that wakes nobody. -/
@[reducible] def lostExt : Ext :=
  futexExt fun f _ p x => if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
    else if f == fk then pure () else throw .illegal

/-- With the lost wake the same run deadlocks. -/
theorem lost_deadlocks : letI := lostExt; Witness.errOf (run handGs) = some .deadlock := by
  unfold run
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **So no memory of the program has the environment with the lost wake**, for any implementation
of the futex contract. -/
theorem lost_no_env (F : IoFutexImpl Tgt) : letI := lostExt
    ¬ (Mem.ofGlobals .fresh handGs).Knows (F.Env slots handIo) := fun hE =>
  letI := lostExt
  mutexCounter_safe ⟨.any, .available⟩ rfl (by decide +kernel) hE (by decide)
    (Witness.errOf_eq_some.mp lost_deadlocks)

attribute [local zig_run] IoFutexCx.mainP Counted.mainOf IoMutexCounterCode.tailOf
  IoFutexCx.dispatchP IoFutexCx.workP Counted.workOf IoFutexCx.loopP Counted.bodyOf IoFutexCx.kB

/-- **Without the lock** the same program races on the counter (a data race is illegal). -/
theorem no_lock_races :
    Witness.errOf (IoFutexCx.runP (fun _ _ => pure ()) (fun _ _ => pure ()) IoFutexCx.orc 300) =
      some .illegal := by
  unfold IoFutexCx.runP
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end IoOpen.IoMutexCounter
