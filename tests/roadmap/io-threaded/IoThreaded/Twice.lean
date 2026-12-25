import IoThreaded.Client
import Proofs.Shared.EventRounds.Code
import ZigLean.Sep.Std.IoEvent
import ZigLean.Sep.Std.IoEventTimed

/-!
# A closed client of `Io.Threaded` with cancelable waits: `threadedTwice`

`threadedTwice` (`iothreaded.zig`) makes `Io.Threaded`'s own `Io` value and runs `twice` with it:
`main` waits for two tasks, one after the other, on one `Io.Event`, with `Io.Event.wait`. That wait
reaches `Io.Threaded.futexWait` through the vtable, which first reads the `threadlocal`
`Thread.current` (`Syscall.start`) and may end with `error.Canceled`; then `main` waits again without
cancelation.

* `cancelSlot_meets`: the vtable's `futexWait` with no timeout is the contract's cancelable wait
  (`futex`) in every memory where its userdata is an aligned address.
* `ready`: `main` is ready for that wait (`IoFutexImpl.Ready`) at every state of the protocol. Its
  part has its `Thread.current` (`idleCell`), and its record lists the program's instances.
  `plain_not_ready`: a part with no instance is not ready, so a protocol that gives `main` the plain
  mode alone has no such proof.
* `threadedTwice_spec`, `threadedTwice_safe`: every schedule gives 36, and none gives an error other
  than a stack overflow, from the program's own start memory. As for `threadedCounter`, the premises
  are those of the model's own operations. The code of a timeout, which this program does not reach,
  names the OS environment (`Os.HasEnv`); the theorems hold for every one.

The proof is `TwiceCode`'s (`Proofs/Shared/EventRounds`), which holds over every `MutexImpl`,
`EventImpl` and wait that meets their contracts. One text for every version and OS.
-/

namespace IoThreaded.Twice

open Zig Zig.Conc Zig.FAssn Zig.EventRounds IoThreaded.Slots IoThreaded.Futex IoThreaded.Client
open Zig.Handoff (timed)
open Zig.EventRounds.TwiceCode (waitRetry)

/-! ## `main` is ready -/

/-- **`main` is ready for a cancelable wait of `Io.Threaded`** wherever its record lists the
program's instances and its part has its `Thread.current`. -/
theorem ready {m : Mem} (hm : m.tlsOf 0 = Mem.mainIds tlsInit) {R : FAssn} {r : Res}
    (h : (idleCell 0 ⋆ R) r) : futex.Ready 0 r m := by
  obtain ⟨r₁, r₂, hd, rfl, h, -⟩ := h
  exact Syscall.code.ready_of_main hm (Array.mem_singleton.mpr rfl) (h.of_sub rfl hd)

/-- **A thread whose part has no memory is not ready**, in any state: the plain mode alone, which a
protocol may give `main` where the implementation asks nothing of it, is not enough here. -/
theorem plain_not_ready {t : ThreadId} {r : Res} {m : Mem} (h : ∀ l, r.heap l = none) :
    ¬ futex.Ready t r m := by
  rintro ⟨b, -, r₁, r₂, -, rfl, hu, -⟩
  obtain ⟨A, S, K, bs, ⟨-, hs, -, -⟩, hb⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hu
  obtain ⟨c, hc, -⟩ := up_bytesAt_cell hb rfl (j := 0) (by rw [hs]; decide)
  have := h (b, 0)
  simp only [FHeap.union_apply] at this
  rw [show r₁.heap (b, 0) = some c from hc] at this
  cases this

/-- The start memory has `main`'s `Thread.current`, which is `null`, for its part. -/
theorem current_start (σ : Placement) : (Mem.ofGlobals σ globals0).Has (idleCell 0) :=
  (Syscall.code.ready_main (by decide +kernel) rfl (Array.mem_singleton.mpr rfl)).1

/-! ## std's event -/

/-- std's translated `Io.futexWaitUncancelable` at an event is the slot's wait. -/
theorem eventWait_eq (v : Slots.Io) (p : Ptr) (e : Io_Event) :
    Io_futexWaitUncancelable__anon_db8d73c2f746 v p e =
      (IoFutexSlots.ops slots).wait v p (IoFutexImpl.bits32 e) := by
  simp only [Io_futexWaitUncancelable__anon_db8d73c2f746, slots, fw, fk, IoFutexSlots.ops,
    IoVtable.read, fsym_norm, StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC,
    CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc, pure_bind, map_bind, bind_pure_unit]
  rfl

/-- std's translated `Io.futexWake` at an event is the slot's wake. -/
theorem eventWake_eq (v : Slots.Io) (p : Ptr) (c : BitVec 32) :
    Io_futexWake__anon_4452949d4fe3 v p c = (IoFutexSlots.ops slots).wake v p c := by
  by_cases h : c = 0 <;>
  simp only [h, Io_futexWake__anon_4452949d4fe3, slots, fw, fk, IoFutexSlots.ops, IoVtable.read,
    ↓reduceIte, fsym_norm, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc,
    pure_bind, map_bind, map_pure, bind_pure_unit]
  rfl

/-- `Io.Event`'s code in this program, with `reset` and `isSet`, over the futex slots of its `Io`
values. -/
def ioEventCode : IoEventCode Tgt (IoFutexSlots.ops slots) where
  ε := Io_Event
  unset := .unset
  waiting := .waiting
  isSet := .is_set
  μ := Io_Event_setLocals
  ν := Io_Event_setExit
  smid := .br3
  sret := .ret
  kX p io
    | .waiting => do
      Zig.callC ((IoFutexSlots.ops slots).wake io p (4294967295 : BitVec 32))
      pure .br3
    | .unset | .is_set => pure .br3
  kS
    | .br3 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  set := Io_Event_set
  set_eq _ _ := by simp only [Io_Event_set, eventWake_eq, IoEventCode.setOf, pure_bind]; rfl
  σ := Io_Event_waitUncancelableLocals
  E := Io_Event_waitUncancelableExit
  ret := .ret
  mid := .br2
  rep := .rep17
  again := Io_Event_waitUncancelable.again17
  kB v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br18
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br18 => pure .rep17
    | e => pure e
  body := Io_Event_waitUncancelable.loop17
  body_eq _ _ := by
    simp only [Io_Event_waitUncancelable.loop17, eventWait_eq, IoEventCode.bodyOf, bind_assoc,
      pure_bind]
    rfl
  kP v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br7
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br7 => pure .br2
    | e => pure e
  kL p io
    | .br2 => Zig.loop (Io_Event_waitUncancelable.loop17 p io) Io_Event_waitUncancelable.again17
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  wait := Io_Event_waitUncancelable
  wait_eq _ _ := by
    simp only [Io_Event_waitUncancelable, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl
  reset := Io_Event_reset
  reset_eq := ⟨Io_Event_resetLocals, Io_Event_resetExit, inferInstance, .ret, _,
    fun _ => rfl, rfl⟩
  peek := Io_Event_isSet
  peek_eq := ⟨Io_Event_isSetLocals, Io_Event_isSetExit, inferInstance, .ret, _, _,
    fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **std's translated `Io.Event` over `Io.Threaded`'s futex** is an event (`EventImpl`). -/
noncomputable def ioEvent : EventImpl Tgt Slots.Io :=
  ioEventCode.implOf futex (futex.Env slots) (futex.env_persistent slots) fun _ _ =>
    futex.env_agreesAt

/-! ## The cancelable slot -/

variable [Os.HasEnv]

/-- The slot `futexWait` of the `Io` value `v`, called with no timeout: `Io.Threaded`'s function. -/
def cancelSlot (v : Slots.Io) : IoCancelSlot Tgt where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := if f == fc then Io_Threaded_futexWait a.1 a.2.1 a.2.2 .none else throw .illegal

/-- **`Io.Threaded`'s `futexWait` meets the contract** where its userdata is an aligned address: with
no timeout it reads no clock and calls the futex code. -/
theorem cancelSlot_meets (p vt : Ptr) :
    futex.CancelSlot (cancelSlot ⟨some p, vt⟩) fc (ptrAligned p 8) where
  wait m hm q e n := by
    obtain ⟨x, h0, h7, h1, h2⟩ := ptrAligned.check8 (Tgt := Tgt) (α := Except ErrName Unit)
      (n := n) hm
    show Io_Threaded_futexWait (some p) q e .none n m = _
    simp only [Io_Threaded_futexWait, StateT.run'_eq, StateT.run_bind,
      CNorm.run_callMC, bind_assoc, pure_bind, map_bind]
    rw [h1]
    simp only [h0, h7, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_pure,
      CNorm.run_callMC, bind_assoc, map_bind, Option.forM]
    rw [h2]
    simp only [optPtrUnwrap, Io_Threaded_io, Io_Timeout_toDurationFromNow, Io_Timeout.tag, fsym_norm,
      CNorm.run_callC, bind_assoc, pure_bind, map_pure, bind_pure, Bool.false_eq_true, ↓reduceIte]
    rfl
  persistent := ptrAligned_persistent p 8

/-- std's translated `Io.futexWait` is the slot's wait. -/
theorem cancelWait_eq (v : Slots.Io) (p : Ptr) (e : Io_Event) :
    Io_futexWait__anon_7262b9431169 v p e = (cancelSlot v).wait p (IoFutexImpl.bits32 e) := by
  simp only [Io_futexWait__anon_7262b9431169, Io_futexWaitTimeout__anon_789ef504e0d5, cancelSlot, fc,
    IoCancelSlot.wait, IoVtable.read, fsym_norm, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc, pure_bind, map_bind,
    bind_pure]
  rfl

/-- `Io.Event.wait`'s code in this program: a wait with one value for the timeout, whose loop does not
decide to stop. -/
def ioEventWaitCode : IoEventTimedCode Tgt (IoFutexSlots.ops slots)
    fun _ : Unit => fun v => (cancelSlot v).wait where
  toIoEventCode := ioEventCode
  τ := Io_Event_waitLocals
  X := Io_Event_waitExit
  xret := .ret
  xmid := .br2
  xrep := .rep17
  past _ _ := pure false
  kT _ _
    | .unset => throw (.site Io_Event_waitLocals 30 .unreachable)
    | .waiting => pure .rep17
    | .is_set => pure (.ret (.ok ()))
  rest _ p v := Zig.loop (Io_Event_wait.loop17 p v) Io_Event_wait.again17
  waitTimeout p v _ := Io_Event_wait p v
  timed_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Io_Event_wait, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl, by rfl, by rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

/-- The generated loop's body is a tick and a pass. -/
theorem loop_eq (p : Ptr) (v : Slots.Io) :
    Io_Event_wait.loop17 p v = (do
      callMC tick
      ioEventWaitCode.pass () () p v) := by
  simp only [Io_Event_wait.loop17, cancelWait_eq, IoEventTimedCode.pass, bind_assoc, pure_bind]
  refine congrArg (callMC tick >>= ·) (funext fun _ => ?_)
  refine congrArg (callC ((cancelSlot v).wait p (IoFutexImpl.bits32 Io_Event.waiting)) >>= ·)
    (funext fun r => ?_)
  rcases r with e | _
  · rfl
  simp only [bind_assoc]
  refine congrArg (atomicLoadAsC Io_Event .acquire 4 p >>= ·) (funext fun x => ?_)
  cases x <;> rfl

/-- What the vtable of `v` holds: the three futex slots' functions. -/
def slotsEnv (v : Slots.Io) : FAssn := futex.Env slots v ⋆ futex.CancelEnv cancelSlot v

/-- **std's translated `Io.Event.wait` over `Io.Threaded`'s `futexWait`** (`EventTimedImpl`), with a
resource `R` in the part of the waiting thread. -/
noncomputable def ioEventWait (R : FAssn) :
    EventTimedImpl Tgt Slots.Io (fun _ : Unit => True) (fun _ => False) (fun _ => False) :=
  ioEventWaitCode.implOf futex ioEvent slotsEnv
    (fun v => (futex.env_persistent slots v).sep (futex.cancelEnv_persistent cancelSlot v))
    (fun _ => R) <|
    ioEventWaitCode.noTimeout_ok Futex.code.cancelWord (fun _ _ h => IoFutexImpl.cancelEnv_wait h.right)
      (again := Io_Event_wait.again17)
      ⟨fun _ p v => by
        show Zig.loop (Io_Event_wait.loop17 p v) Io_Event_wait.again17 = _
        simp only [loop_eq]
        rfl, rfl, fun _ => rfl⟩
      fun _ => rfl

/-! ## The program -/

/-- `twice`'s generated code (`TwiceCode`). Its tasks have an instance of
`Io.Threaded.Thread.current`. -/
noncomputable def twiceCode : TwiceCode Tgt Slots.Io where
  M := ioMutex
  Ev := ioEvent
  asrt := debug_assert
  wait := waitRetry ioEvent Io_Event_wait
  add := iothreaded_add
  add_eq := ⟨iothreaded_addLocals, iothreaded_addExit, inferInstance, .ret, _, fun _ _ => rfl, rfl⟩
  next := iothreaded_next
  next_eq := ⟨iothreaded_nextLocals, iothreaded_nextExit, inferInstance, .ret, _, fun _ _ => by
    simp only [iothreaded_next, nextOf, waitRetry, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, fun _ => rfl⟩
  sw := Tgt.iothreaded_add
  argOf
    | .iothreaded_add a => some a
    | _ => none
  tls := tlsInit
  tls_ok := by decide +kernel
  dispatch := dispatch
  dispatch_eq
    | .iothreaded_add _, _, h => by cases h; rfl
    | .iothreaded_work _, _, h => nomatch h
  β := iothreaded_Box
  z := { m := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) },
         ev := Io_Event.unset, v := 0 }
  main := iothreaded_twice
  main_eq := ⟨iothreaded_twiceLocals, iothreaded_twiceExit, .ret, .br18,
    fun p io x t e => match e with
      | .br18 u => tailOf iothreaded_next .ret p io x t u
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : iothreaded_twiceLocals) with b := p }, iothreaded_twiceLocals.b,
    fun _ => by
      simp only [iothreaded_twice, mainOf, tailOf, pure_bind]
      rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The results -/

/-- The program's globals and the environment of its `Io` value, in the start memory. -/
theorem env_start (σ : Placement) : ∃ io : Slots.Io, iothreaded_threadedTwice = iothreaded_twice io ∧
    (Mem.ofGlobals σ globals0).Knows (slotsEnv io) := by
  obtain ⟨s, v, bs, vt, hs, hv, hc, hw, hk, -, he⟩ := programs_eq
  refine ⟨_, he, ?_⟩
  obtain ⟨hz, hdc, hdw, hdk⟩ := vtable_slots vt
  rw [hc] at hdc
  rw [hw] at hdw
  rw [hk] at hdk
  generalize Enc.encode vt = bv at hv hz hdc hdw hdk
  have hp := ptrAligned.of_global (σ := σ) globals_fit hs (show 0 < 8 by decide)
  exact .sep (futex.env_persistent slots _) (IoFutexImpl.Slots.env (slot_meets _ _) hp
      (IoFutexSlots.known_of_global (v := 0) hv (by decide) (by decide) rfl
        (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
        (show 0 + 104 + 8 ≤ _ by omega) (show 0 + 112 + 8 ≤ _ by omega) hdw hdk))
    (IoFutexImpl.CancelSlot.env (cancelSlot_meets _ _) hp
      (IoVtable.slot_of_global (v := 0) hv (by decide) (by decide) rfl
        (show (0 + 96) % 8 = 0 by decide) (show 0 + 96 + 8 ≤ _ by omega) hdc))

/-- **`main` is ready at every state of the protocol**, with its `Thread.current` in its part. -/
theorem main_ready (io : Slots.Io) : letI := twiceCode.site globals0 (slotsEnv io)
    ∀ G m r, timed (idleCell 0) r → L.part (G 0) = r → m.current = 0 →
      (twiceCode.P io).inv G m → futex.Ready 0 r m :=
  letI := twiceCode.site globals0 (slotsEnv io)
  fun _ _ _ hr _ _ ⟨_, _, hU⟩ => ready hU.shape.tls_main hr

section Results

variable (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}

include henv

/-- **`threadedTwice` gives 36 under every schedule** (every oracle `o`, every `fuel`), from the
program's start memory, whether or not its waits are canceled. -/
theorem threadedTwice_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o iothreaded_threadedTwice (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 36 := by
  obtain ⟨io, he, hE⟩ := env_start σ
  rw [he] at h
  exact twiceCode.run_spec io globals_fit (fun _ h => h.left) (fun _ h => h.left) hE (current_start σ)
    (letI := twiceCode.site globals0 (slotsEnv io);
      twiceCode.waitRetry_ok io (fun _ _ hi => (gives hi).left) (ioEventWait (idleCell 0)) gives
        (to := ()) trivial (main_ready io)) env henv h

/-- **No run of `threadedTwice` gives an error** other than a stack overflow: no data race, no
deadlock at the kernel's futex, no illegal call through the vtable, no read of an undefined
`Thread.current`, no failed assertion, no panic. -/
theorem threadedTwice_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o iothreaded_threadedTwice (mem0 σ)).run ≠ some (.error e) := by
  obtain ⟨io, he, hE⟩ := env_start σ
  rw [he]
  exact twiceCode.run_safe io globals_fit (fun _ h => h.left) (fun _ h => h.left) hE (current_start σ)
    (letI := twiceCode.site globals0 (slotsEnv io);
      twiceCode.waitRetry_ok io (fun _ _ hi => (gives hi).left) (ioEventWait (idleCell 0)) gives
        (to := ()) trivial (main_ready io)) env henv hne

end Results

end IoThreaded.Twice
