import IoThreaded.TimedEvent

/-!
# A closed client of `Io.Threaded` whose waits have a timeout: `threadedTwiceTimed`

`threadedTwiceTimed` (`iothreaded.zig`) makes `Io.Threaded`'s own `Io` value and runs `twiceTimed` with it:
`main` waits for two tasks, one after the other, on one `Io.Event`, with `Io.Event.waitTimeout` and a
timeout of a millisecond on the clock `awake`. The task sets the event while `main` waits, before or after
the timeout. When the wait ends with `error.Timeout` or `error.Canceled`, `main` waits again without one.

* `twiceTimed_spec`, `twiceTimed_safe`: from the program's own start memory and over its own `Io` value
  (`threadedIo`), `twiceTimed` gives 36 under every schedule and no schedule gives an error other than a
  stack overflow, **for every timeout** with `Ok` (`TimedEvent`): none, a duration or a deadline, on every
  clock of OSK-01.
* `threadedTwiceTimed_spec`, `threadedTwiceTimed_safe`: so does the closed program.

The premises are the OS rows: the futex with and without a timeout (OSF-01, OSF-02) and the clock
(OSK-01), of which the proof uses that a reading fits a `timespec` (`Os.Env.ClockLt`), not that a clock
does not go back. These hypotheses hold together (`TimedRuns.closed_safe`). The proof is `TwiceCode`'s
(`Proofs/Shared/EventRounds`), as `tests/roadmap/event-reuse`'s for an abstract `Io`. One text for every
version and OS.
-/

namespace IoThreaded.TwiceTimed

open Zig Zig.Conc Zig.FAssn Zig.EventRounds Zig.EventRounds.TwiceCode
open IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice IoThreaded.Clock
open IoThreaded.TimedEvent
open Zig.Handoff (timed)

variable [Os.HasEnv]

/-! ## The program -/

/-- `twiceTimed`'s generated code (`TwiceCode`) for the timeout `to`: `twice` with the wait with that
timeout first in each round. -/
noncomputable def timedCode (to : Io_Timeout) : TwiceCode Tgt Slots.Io := { twiceCode with
  wait := waitRetry ioEvent fun p io => Io_Event_waitTimeout p io to
  next := fun p io => iothreaded_nextTimed p io to
  next_eq := ⟨iothreaded_nextTimedLocals, iothreaded_nextTimedExit, inferInstance, .ret, _, fun _ _ => by
    simp only [iothreaded_nextTimed, nextOf, waitRetry, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, fun _ => rfl⟩
  main := fun io => iothreaded_twiceTimed io to
  main_eq := ⟨iothreaded_twiceTimedLocals, iothreaded_twiceTimedExit, .ret, .br19,
    fun p io x t e => match e with
      | .br19 u => tailOf (fun p io => iothreaded_nextTimed p io to) .ret p io x t u
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : iothreaded_twiceTimedLocals) with b := p }, iothreaded_twiceTimedLocals.b,
    fun _ => by simp only [iothreaded_twiceTimed, mainOf, tailOf, pure_bind]; rfl,
    fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ }

/-- A millisecond on the clock `awake`. -/
def millisecond : Io_Timeout := .duration { raw := { nanoseconds := 1000000 }, clock := .awake }

/-- The closed program's timeout is one of those of the wait. -/
theorem millisecond_ok : Ok millisecond := duration_ok rfl (by decide) (by decide)

set_option maxRecDepth 4000 in
/-- An `Io.VTable`'s bytes hold the slot `now` at 704. -/
theorem vtable_now (vt : Io_VTable) : 712 ≤ (Enc.encode vt).size ∧
    Enc.decode ((Enc.encode vt).extract 704 (704 + Enc.size Ptr)) = pure vt.now := by
  unfold instEncIo_VTable
  refine ⟨Nat.le_trans (by decide) (Nat.le_of_eq
      (@LawfulEnc.size_encode _ _ (Enc.record_lawful ?hl ?ho fun _ => rfl) vt).symm),
    Enc.record_field (α := Ptr) (v := vt) (i := 88) (o := 704) ?hl ?ho ?h0⟩
  case ho => decide +kernel
  case h0 => simp only [Enc.Parts.parts, List.getElem?_cons_succ, List.getElem?_cons_zero]
  repeat first | exact (inferInstance : LawfulEnc Ptr) | refine ⟨inferInstance, ?_⟩

/-- **The program runs on `Io.Threaded`'s own `Io` value** `threadedIo`, as the slot `futexWait` does
when it reads the clock: its userdata is the global `storage`, and its vtable a `const` global with
`Io.Threaded`'s functions. The numbers of the globals depend on the version. -/
theorem program_eq : ∃ (s v : Nat) (bs : Array Byte) (vt : Io_VTable),
    globals0[s]? = some (bs, 8, .global) ∧ globals0[v]? = some (Enc.encode vt, 8, .constGlobal) ∧
      (vt.futexWait = fc ∧ vt.futexWaitUncancelable = fw ∧ vt.futexWake = fk ∧ vt.now = fnow) ∧
      (∀ p, Io_Threaded_io p = pure ⟨some p, ⟨some v, 0⟩⟩) ∧
      iothreaded_threadedTwiceTimed =
        iothreaded_twiceTimed ⟨some ⟨some s, 0⟩, ⟨some v, 0⟩⟩ millisecond := by
  first
  | refine ⟨107, 108, _, _, rfl, rfl, ⟨by rfl, by rfl, by rfl, by rfl⟩, fun _ => by rfl, ?_⟩ <;>
    simp only [iothreaded_threadedTwiceTimed, iothreaded_threadedOf, Io_Threaded_io, millisecond,
      fsym_norm, bind_pure]
  | refine ⟨110, 111, _, _, rfl, rfl, ⟨by rfl, by rfl, by rfl, by rfl⟩, fun _ => by rfl, ?_⟩ <;>
    simp only [iothreaded_threadedTwiceTimed, iothreaded_threadedOf, Io_Threaded_io, millisecond,
      fsym_norm, bind_pure]

/-! ## The start of `main` -/

/-- **`main` is ready at every state of the protocol**, with its `Thread.current` in its part. -/
theorem main_ready (to : Io_Timeout) (io : Slots.Io) :
    letI := (timedCode to).site globals0 (timedEnv io)
    ∀ G m r, timed (clock io) r → L.part (G 0) = r → m.current = 0 →
      ((timedCode to).P io).inv G m → futex.Ready 0 r m :=
  letI := (timedCode to).site globals0 (timedEnv io)
  fun _ _ _ hr _ _ ⟨_, _, hU⟩ => by
    have h := sep_mono_left (P := clock io) (fun _ h => h.right) hr
    rw [sep_left_comm_eq, sep_assoc_eq] at h
    exact ready hU.shape.tls_main h

variable (hlt : Os.HasEnv.env.ClockLt)

include hlt

/-- **The start memory has all that the client needs of its `Io`**: the vtable's three futex slots, and
for `main` the clock's state and its `Thread.current`, which is `null`. -/
theorem start (σ : Placement) : ∃ io : Slots.Io,
    iothreaded_threadedTwiceTimed = iothreaded_twiceTimed io millisecond ∧
      (Mem.ofGlobals σ globals0).Knows (timedEnv io) ∧ (Mem.ofGlobals σ globals0).Has (clock io) := by
  obtain ⟨s, v, bs, vt, hs, hv, ⟨hc, hw, hk, hn⟩, hio, he⟩ := program_eq
  refine ⟨_, he, ?_⟩
  obtain ⟨hz, hdc, hdw, hdk⟩ := vtable_slots vt
  obtain ⟨hz', hdn⟩ := vtable_now vt
  rw [hc] at hdc
  rw [hw] at hdw
  rw [hk] at hdk
  rw [hn, show Enc.size Ptr = 8 from rfl] at hdn
  generalize Enc.encode vt = bv at hv hz hdc hdw hdk hz' hdn
  have hdn : Enc.decode (bv.extract (0 + 704) (0 + 704 + 8)) = pure fnow := by
    simpa only [Nat.zero_add] using hdn
  have hp := ptrAligned.of_global (σ := σ) globals_fit hs (show 0 < 8 by decide)
  have hns : (Mem.ofGlobals σ globals0).NoStack := Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ _).1
  refine ⟨.sep (futex.env_persistent slots _) (IoFutexImpl.Slots.env (slot_meets _ _) hp
      (IoFutexSlots.known_of_global (v := 0) hv (by decide) (by decide) rfl
        (show (0 + 104) % 8 = 0 by decide) (show (0 + 112) % 8 = 0 by decide)
        (show 0 + 104 + 8 ≤ _ by omega) (show 0 + 112 + 8 ≤ _ by omega) hdw hdk))
    (IoFutexImpl.TimedSlot.env (timedSlot_meets (hio _)) hp
      (IoVtable.slot_of_global (v := 0) hv (by decide) (by decide) rfl
        (show (0 + 96) % 8 = 0 by decide) (show 0 + 96 + 8 ≤ _ by omega) hdc)), ?_⟩
  have hcur : (Mem.ofGlobals σ globals0).Has (up (pts ⟨some 0, 0⟩ 8 (none : Option Ptr))) :=
    .of_global (by decide +kernel) rfl (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _) (by decide)
      (by decide)
  refine ((hcur.sep_clock hns (ptrAligned_persistent ⟨some s, 0⟩ 8) hp
    fun r h _ => by rw [h.2.2]; rfl).sep_known
      ((clockSlot ⟨some ⟨some s, 0⟩, ⟨some v, 0⟩⟩).slot_persistent 704 fnow)
      (IoVtable.slot_of_global (v := 0) hv (by decide) (by decide) rfl
        (show (0 + 704) % 8 = 0 by omega) (show 0 + 704 + 8 ≤ _ by omega) hdn)).mono
    fun r h => clock_of_slot hlt ?_
  rw [sep_left_comm_eq] at h
  exact sep_mono (fun _ h => .of_pts h)
    (fun _ => sep_mono_right fun _ => sep_mono_left fun _ h => ⟨_, h⟩) h

/-! ## The results -/

section Results

omit hlt

variable (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}

include henv

section Every

variable {io : Slots.Io} (hE : (Mem.ofGlobals σ globals0).Knows (timedEnv io))
  (hK : (Mem.ofGlobals σ globals0).Has (clock io)) {to : Io_Timeout} (hto : Ok to)

include hE hK hto

/-- **`twiceTimed` gives 36 under every schedule** (every oracle `o`, every `fuel`), from the program's
start memory, for every timeout with `Ok`, over the `Io` value that `Io.Threaded` makes (`start`). -/
theorem twiceTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (iothreaded_twiceTimed io to) (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 36 :=
  (timedCode to).run_spec io globals_fit (fun _ h => h.left) (fun _ h => h.left) hE hK
    (letI := (timedCode to).site globals0 (timedEnv io);
      (timedCode to).waitRetry_ok io (fun _ _ hi => (gives hi).left) ioEventTimed gives hto
        (main_ready to io)) env henv h

/-- **No such run gives an error** other than a stack overflow. -/
theorem twiceTimed_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (iothreaded_twiceTimed io to) (mem0 σ)).run ≠ some (.error e) :=
  (timedCode to).run_safe io globals_fit (fun _ h => h.left) (fun _ h => h.left) hE hK
    (letI := (timedCode to).site globals0 (timedEnv io);
      (timedCode to).waitRetry_ok io (fun _ _ hi => (gives hi).left) ioEventTimed gives hto
        (main_ready to io)) env henv hne

end Every

include hlt

/-- **`threadedTwiceTimed` gives 36 under every schedule**, from the program's start memory, whether or
not its waits time out or are canceled. -/
theorem threadedTwiceTimed_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o iothreaded_threadedTwiceTimed (mem0 σ)).run =
      some (.ok (v, m))) : v = .ok 36 := by
  obtain ⟨io, he, hE, hK⟩ := start hlt σ
  rw [he] at h
  exact twiceTimed_spec env henv hE hK millisecond_ok h

/-- **No run of `threadedTwiceTimed` gives an error** other than a stack overflow: no data race, no
deadlock at the kernel's futex, no illegal call through the vtable, no read of an undefined
`Thread.current`, no overflow of std's clock arithmetic, no failed assertion, no panic. -/
theorem threadedTwiceTimed_safe {e : Error} (hne : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o iothreaded_threadedTwiceTimed (mem0 σ)).run ≠ some (.error e) := by
  obtain ⟨io, he, hE, hK⟩ := start hlt σ
  rw [he]
  exact twiceTimed_safe env henv hE hK millisecond_ok hne

end Results

end IoThreaded.TwiceTimed
