import IoThreaded.Futex
import Proofs.Shared.MutexCounter.IoCode
import ZigLean.Sep.Core.StartSize
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Sync.IoSlots

/-!
# A closed client of `Io.Threaded`: `threadedCounter`

`threadedCounter` (`iothreaded.zig`) makes `Io.Threaded`'s own `Io` value and runs `mutexCounter`
with it: two threads add 1 two times each to a counter, under std's own `Io.Mutex`. Every call on
the way is translated: `Io.Mutex` calls std's wrappers, these read the vtable that `Io.Threaded.io`
gives, and the vtable's futex slots are `Io.Threaded`'s functions, down to the kernel's futex.

* `slot_meets`: `Io.Threaded`'s two slot functions are the contract's wait and wake (`futex`) in
  every memory where their userdata is an aligned address, which is all that they check of it.
* `threadedCounter_spec`, `threadedCounter_safe`: every schedule gives 4, and none gives an error
  other than a stack overflow. The program has no environment, so the only premises are those of the
  model's own operations: the OS futex (OSF-01, OSF-02) and the threads. The start memory is the
  program's own (`mem0`).

The proof is `IoMutexCounterCode`'s (`Proofs/Shared/MutexCounter/IoCode.lean`), which holds over
every `MutexImpl`. This file gives the translation's names and equations; one text for every version
and OS.
-/

namespace IoThreaded.Client

open Zig Zig.Conc Zig.MutexCounter IoThreaded.Slots IoThreaded.Futex

/-! ## The slots -/

/-- `Io.Threaded`'s `futexWait`, `futexWaitUncancelable` and `futexWake` in the program's function
table. -/
def fc : Ptr := ⟨some 13, 0⟩
def fw : Ptr := ⟨some 14, 0⟩
def fk : Ptr := ⟨some 15, 0⟩

/-- The futex slots of the `Io` value `v`, with the program's call through a pointer of their type:
its functions of that type are the two of `Io.Threaded`, and it has no environment. -/
def slots (v : Slots.Io) : IoFutexSlots Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 104
  offWake := 112
  call f a :=
    if f == fw then Io_Threaded_futexWaitUncancelable a.1 a.2.1 a.2.2
    else if f == fk then Io_Threaded_futexWake a.1 a.2.1 a.2.2 else throw .illegal

/-- **`Io.Threaded`'s two slot functions meet the contract** where their userdata is an aligned
address: they check it and call the futex code. -/
theorem slot_meets (p vt : Ptr) : futex.Slots (slots ⟨some p, vt⟩) fw fk (ptrAligned p 8) where
  wait m hm q e n := by
    obtain ⟨x, h0, h7, h1, h2⟩ := ptrAligned.check8 (Tgt := Tgt) (α := Unit) (n := n) hm
    show Io_Threaded_futexWaitUncancelable (some p) q e n m = _
    simp only [Io_Threaded_futexWaitUncancelable, StateT.run'_eq, StateT.run_bind,
      CNorm.run_callMC, bind_assoc, pure_bind, map_bind]
    rw [h1]
    simp only [h0, h7, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, bind_assoc, map_bind, Option.forM]
    rw [h2]
    simp only [optPtrUnwrap, fsym_norm, CNorm.run_callC, bind_assoc, pure_bind, map_pure,
      bind_pure_unit]
    rfl
  wake m hm q c n := by
    obtain ⟨x, h0, h7, h1, h2⟩ := ptrAligned.check8 (Tgt := Tgt) (α := Unit) (n := n) hm
    show Io_Threaded_futexWake (some p) q c n m = _
    simp only [Io_Threaded_futexWake, StateT.run'_eq, StateT.run_bind,
      CNorm.run_callMC, bind_assoc, pure_bind, map_bind]
    rw [h1]
    simp only [h0, h7, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, bind_assoc, map_bind, Option.forM]
    rw [h2]
    simp only [optPtrUnwrap, fsym_norm, CNorm.run_callC, bind_assoc, pure_bind, map_pure,
      bind_pure_unit]
    rfl
  persistent := ptrAligned_persistent p 8

/-- std's translated `Io.futexWaitUncancelable` is the slot's wait: at a mutex, an event and a
condition's epoch. -/
theorem wait_eq (v : Slots.Io) (p : Ptr) :
    (∀ e : Io_Mutex_State, Io_futexWaitUncancelable__anon_66142888cd0b v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : Io_Event, Io_futexWaitUncancelable__anon_db8d73c2f746 v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) ∧
    (∀ e : BitVec 32, Io_futexWaitUncancelable__anon_71adb1d04dcd v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e)) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · simp only [Io_futexWaitUncancelable__anon_66142888cd0b,
      Io_futexWaitUncancelable__anon_db8d73c2f746, Io_futexWaitUncancelable__anon_71adb1d04dcd,
      slots, fw, fk, IoFutexSlots.ops, IoVtable.read, fsym_norm, StateT.run'_eq, StateT.run_bind,
      StateT.run_pure, CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc,
      pure_bind, map_bind, bind_pure_unit]
    rfl

/-- std's translated `Io.futexWake` is the slot's wake, at the same three. -/
theorem wake_eq (v : Slots.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_abb0e28be9a9 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_4452949d4fe3 v p c = (IoFutexSlots.ops slots).wake v p c ∧
    Io_futexWake__anon_61005c422fa7 v p c = (IoFutexSlots.ops slots).wake v p c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · by_cases h : c = 0 <;>
    simp only [h, Io_futexWake__anon_abb0e28be9a9, Io_futexWake__anon_4452949d4fe3,
      Io_futexWake__anon_61005c422fa7, slots, fw, fk, IoFutexSlots.ops, IoVtable.read,
      ↓reduceIte, fsym_norm, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc,
      pure_bind, map_bind, map_pure, bind_pure_unit]
    rfl

/-! ## std's mutex over them -/

/-- The states of `Io.Mutex`. -/
def ioMutexS : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program, over the futex slots of its `Io` values. -/
def ioMutexCode : IoMutexCode Tgt (IoFutexSlots.ops slots) where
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
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, wait_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, wait_eq, IoMutexCode.lockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, wake_eq, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **std's translated `Io.Mutex` over `Io.Threaded`'s futex** is a mutex (`MutexImpl`). -/
noncomputable def ioMutex : MutexImpl Tgt Slots.Io :=
  ioMutexCode.implOf futex (futex.Env slots) (futex.env_persistent slots) fun _ _ =>
    futex.env_agreesAt

/-! ## The program -/

instance : LawfulEnc Slots.Io :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc Ptr)⟩) (by decide)
    fun _ => rfl

/-- `work`'s generated code: the counted loop between `Io.Mutex`'s `lock` and `unlock`. -/
def worker : Counted.Code Tgt ioMutex.lock ioMutex.unlock 16 20 where
  σ := iothreaded_workLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := iothreaded_workExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := iothreaded_work.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := iothreaded_work.loop4
  body_eq _ := by simp only [iothreaded_work.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := iothreaded_work
  work_eq _ := by simp only [iothreaded_work, Counted.workOf]; rfl

/-- `mutexCounter`'s generated code (`IoMutexCounterCode`). Its thread has an instance of
`Io.Threaded.Thread.current`. -/
noncomputable def code : IoMutexCounterCode Tgt Slots.Io where
  M := ioMutex
  hM := rfl
  μ := Io_Mutex
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zM_bytes := by decide +kernel
  W := worker
  sw := Tgt.iothreaded_work
  workOf
    | .iothreaded_work p => some p
    | _ => none
  tls := tlsInit
  tls_ok := by decide +kernel
  dispatch := dispatch
  dispatch_eq
    | .iothreaded_work _, _, h => by cases h; rfl
    | .iothreaded_add _, _, h | .iothreaded_producer _, _, h => nomatch h
  Mn := {
    σ := iothreaded_mutexCounterLocals
    init p := { (default : iothreaded_mutexCounterLocals) with c := p }
    cOf s := s.c
    E := iothreaded_mutexCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := iothreaded_mutexCounter
    main_eq _ := by
      simp only [iothreaded_mutexCounter, Counted.mainOf, IoMutexCounterCode.tailOf, pure_bind]
      rfl }

set_option maxRecDepth 4000 in
/-- An `Io.VTable`'s bytes reach past its three futex slots, and hold them at 96, 104 and 112. -/
theorem vtable_slots (vt : Io_VTable) : 120 ≤ (Enc.encode vt).size ∧
    Enc.decode ((Enc.encode vt).extract 96 (96 + Enc.size Ptr)) = pure vt.futexWait ∧
    Enc.decode ((Enc.encode vt).extract 104 (104 + Enc.size Ptr)) = pure vt.futexWaitUncancelable ∧
      Enc.decode ((Enc.encode vt).extract 112 (112 + Enc.size Ptr)) = pure vt.futexWake := by
  unfold instEncIo_VTable
  refine ⟨Nat.le_trans (by decide) (Nat.le_of_eq
      (@LawfulEnc.size_encode _ _ (Enc.record_lawful ?hl ?ho fun _ => rfl) vt).symm),
    Enc.record_field (α := Ptr) (v := vt) (i := 12) (o := 96) ?hl ?ho ?h0,
    Enc.record_field (α := Ptr) (v := vt) (i := 13) (o := 104) ?hl ?ho ?h1,
    Enc.record_field (α := Ptr) (v := vt) (i := 14) (o := 112) ?hl ?ho ?h2⟩
  case ho => decide +kernel
  case h0 | h1 | h2 => simp only [Enc.Parts.parts, List.getElem?_cons_succ, List.getElem?_cons_zero]
  repeat first | exact (inferInstance : LawfulEnc Ptr) | refine ⟨inferInstance, ?_⟩

/-- **The programs run on `Io.Threaded`'s own `Io` value**: its userdata is the global `threaded`, and
its vtable a `const` global with `Io.Threaded`'s three futex functions. The programs' code gives the
numbers of the two globals, which depend on the version. -/
theorem programs_eq : ∃ (s v : Nat) (bs : Array Byte) (vt : Io_VTable),
    globals0[s]? = some (bs, 8, .global) ∧ globals0[v]? = some (Enc.encode vt, 8, .constGlobal) ∧
      vt.futexWait = fc ∧ vt.futexWaitUncancelable = fw ∧ vt.futexWake = fk ∧
      iothreaded_threadedCounter = iothreaded_mutexCounter ⟨some ⟨some s, 0⟩, ⟨some v, 0⟩⟩ ∧
      ∀ [Os.HasEnv], iothreaded_threadedTwice = iothreaded_twice ⟨some ⟨some s, 0⟩, ⟨some v, 0⟩⟩ ∧
        ∀ all, iothreaded_threadedHandoff all =
          iothreaded_handoff ⟨some ⟨some s, 0⟩, ⟨some v, 0⟩⟩ all := by
  refine' ⟨_, _, _, _, ?hs, ?hv, ?hc, ?hw, ?hk, ?counter, ⟨?twice, fun _ => ?handoff⟩⟩
  case counter => simp only [iothreaded_threadedCounter, Io_Threaded_io, fsym_norm, bind_pure]; rfl
  case hs | hv | hc | hw | hk => rfl
  case twice => simp only [iothreaded_threadedTwice, Io_Threaded_io, fsym_norm, bind_pure]
  case handoff => simp only [iothreaded_threadedHandoff, Io_Threaded_io, fsym_norm, bind_pure]

/-- The `Io` value of the closed programs, from the code of one of them. -/
def programIo : { io : Slots.Io // iothreaded_threadedCounter = iothreaded_mutexCounter io } := by
  refine ⟨?io, ?h⟩
  case h => simp only [iothreaded_threadedCounter, Io_Threaded_io, fsym_norm, bind_pure]; rfl

/-- **`Io.Threaded`'s own `Io` value**: its userdata is the global `threaded`, and its vtable a `const`
global. -/
def threadedIo : Slots.Io := programIo.1

set_option maxRecDepth 8000 in
/-- The sizes of the program's globals, without their bytes (`ZigLean/Sep/Core/StartSize.lean`). -/
def globalSizes : { ns : List Nat // globals0.map (fun g => g.1.size) = ns } := by
  refine ⟨?ns, ?sizes⟩
  case sizes =>
    simp only [globals0, List.map_cons, List.map_nil, size_splice, Enc.size_record,
      Enc.partSizes_cons, Enc.partSizes_last, Enc.size_vector, LawfulEnc.size_encode,
      Array.size_replicate]
    rfl

/-- The program's globals fit the address space. -/
theorem globals_fit : Mem.GlobalsFit globals0 := .of_sizes globalSizes.2 (by decide +kernel)

/-- **The start memory has the environment** of the mutex for the program's `Io`. -/
theorem env_start (σ : Placement) : ∃ io : Slots.Io,
    iothreaded_threadedCounter = iothreaded_mutexCounter io ∧
      (Mem.ofGlobals σ globals0).Knows (futex.Env slots io) := by
  obtain ⟨s, v, bs, vt, hs, hv, -, hw, hk, he, -⟩ := programs_eq
  refine ⟨_, he, ?_⟩
  obtain ⟨hz, -, hdw, hdk⟩ := vtable_slots vt
  rw [hw] at hdw
  rw [hk] at hdk
  generalize Enc.encode vt = bv at hv hz hdw hdk
  exact IoFutexImpl.Slots.env (slot_meets _ _)
    (ptrAligned.of_global globals_fit hs (by decide))
    (IoFutexSlots.known_of_global (v := 0) hv (by decide) (by decide) rfl
      (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
      (show 0 + 104 + 8 ≤ _ by omega) (show 0 + 112 + 8 ≤ _ by omega) hdw hdk)

section Results

variable (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}

include henv

/-- **`threadedCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), from the
program's start memory. -/
theorem threadedCounter_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o iothreaded_threadedCounter (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 4 := by
  obtain ⟨io, he, hE⟩ := env_start σ
  rw [he] at h
  exact code.run_spec env henv globals_fit io hE h

/-- **No run of `threadedCounter` gives an error** other than a stack overflow: no data race on the
counter, no deadlock at the kernel's futex, no illegal call through the vtable, no panic. -/
theorem threadedCounter_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o iothreaded_threadedCounter (mem0 σ)).run ≠
      some (.error e) := by
  obtain ⟨io, he, hE⟩ := env_start σ
  rw [he]
  exact code.run_safe env henv globals_fit io hE hne

end Results

end IoThreaded.Client
