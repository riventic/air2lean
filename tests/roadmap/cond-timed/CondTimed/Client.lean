import CondTimed.Spec
import Proofs.Shared.Handoff.CancelCode
import ZigLean.Sep.Std.ThreadEventTimed

/-!
# A client of std's `Thread.Condition.timedWait`, for every timeout

`handoff` of `cond_timed.zig`: `main` spawns a producer and receives its value. `receive` waits with
std's `timedWait` and returns `error.Timeout` when that wait did; `main` then receives again without a
timeout. `handoff_spec`: the result is 7 under every schedule. `handoff_safe`: no schedule gives an
error (no race, no deadlock, no panic, no overflow in `std.time.Timer`).

They hold for every timeout and every environment whose clocks premise OSK-01 allows (`Os.Env.ClockLt`)
and whose timer clock has readings that are at most `2^64 - 10^9` nanoseconds apart (`Os.ElapsedFits` on
`readings`; `Runs.lean`, `overflow_run`, is a run that panics without it). `handoff_spec_osk` and
`handoff_safe_osk` have premise OSK-03 (`Os.Env.ClockFits`) in its place, which gives it (`readings_fit`).
There are such environments (`clocks_exist`). `main` owns the clock's state from
its start to its end, so only `main` can wait with a timeout.

The proof is `CancelHandoffCode`'s (`Proofs/Shared/Handoff/CancelCode.lean`), which uses the contracts of
the sync objects only: `CondTimedImpl` for `timedWait`, `CondImpl`, `MutexImpl` and `EventImpl` for the
others (`Base.lean`, `Spec.lean`). This file gives the translation's names and equations. std's functions
of these versions take no `Io`; the contracts' argument is `⟨⟩`.
-/

namespace CondTimed.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff Zig.Os CondTimed CondTimed.Spec
open Zig.Handoff.CancelHandoffCode (producerOf loopOf readOf receiveOf tailOf mainOf)

variable [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)

/-- The translation's `bool`, of `ready`. -/
abbrev eb : BoolEnc := .loose

/-! ## The program -/

/-- `receive`'s generated code, with the timeout `ns`. -/
def receiver (ns : BitVec 64) : ReceiverCode mutex eb (fun p io q => (timedCond hv hV).waitTimeout p io q ns)
    (fun x => !isNonErr x) ReceiverCode.failed .ok where
  σ := receiveLocals
  E := receiveExit
  stop := .br4
  rep := .rep5
  ret := .ret
  again := receive.again5
  after p _ x := do
    match ← ((match x with
      | .error _ => do
        let e ← callRC (unwrapErr x)
        callC (Thread_Mutex_unlock p)
        pure (.ret (.error e))
      | .ok _ => pure .br6) : CM Tgt receiveLocals receiveExit) with
    | .br6 => pure .rep5
    | e => pure e
  after_eq _ _ x := by
    cases x
    · simp only [bind_assoc, pure_bind]; rfl
    · rfl
  body p _ := receive.loop5 p ns
  body_eq _ _ := by
    simp only [receive.loop5, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br4 => readOf (fun p _ => Thread_Mutex_unlock p) (fun v => .ret (.ok v)) p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive p _ := receive p ns
  receive_eq _ _ := by simp only [receive, receiveOf, readOf, pure_bind]; rfl

/-- `receiveUntimed`'s generated code. -/
def receiverU : ReceiverCode mutex eb Spec.cond.wait (fun _ => false) (fun _ => 0) fun v => v where
  σ := receiveUntimedLocals
  E := receiveUntimedExit
  stop := .br3
  rep := .rep4
  ret := .ret
  again := receiveUntimed.again4
  after _ _ _ := pure .rep4
  after_eq _ _ _ := rfl
  body p _ := receiveUntimed.loop4 p
  body_eq _ _ := by
    simp only [receiveUntimed.loop4, loopOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k p io
    | .br3 => readOf (fun p _ => Thread_Mutex_unlock p) .ret p io
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  receive p _ := receiveUntimed p
  receive_eq _ _ := by simp only [receiveUntimed, receiveOf, readOf, pure_bind]; rfl

/-- The `Box`'s start value, which `main` stores. The mutex is one word on each target, under other field
names. -/
abbrev box : Box :=
  { m := ⟨⟨⟨0#32⟩⟩⟩,
    c := { impl := { state := { raw := 0#32 }, epoch := { raw := 0#32 } } },
    done := { impl := { state := { raw := 0#32 } } }, v := 0#32, ready := false }

/-- A producer's target and its argument. -/
def argOf : Tgt → Option (Ptr × Zig.Io × Bool)
  | .producer (p, all) => some (p, ⟨⟩, all)

/-- The producer's spawn target. The producer is a variable in the proof, so that nothing unfolds it. -/
theorem dispatch_producer (p : Ptr) (all : Bool) :
    dispatch (.producer (p, all)) = (fun _ => ()) <$> producer p all :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p all)

/-- `handoff`'s generated code (`CancelHandoffCode`), with the timeout `ns`. -/
def code (ns : BitVec 64) : CancelHandoffCode Tgt Zig.Io where
  M := mutex
  C := Spec.cond
  Ev := event
  wait p io q := (timedCond hv hV).waitTimeout p io q ns
  eb := eb
  producer p _ all := producer p all
  producer_eq := ⟨producerLocals, producerExit, inferInstance, .ret, _, fun _ _ _ => by
    simp only [producer, producerOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩
  X := receiver hv hV ns
  XU := receiverU
  sw a := .producer (a.1, a.2.2)
  argOf := argOf
  dispatch := dispatch
  dispatch_eq
    | .producer (p, all), _, h => by
      cases h
      exact (dispatch_producer p all).trans ((fun x => (rfl : x = ConcM.withTls [] x)) _)
  β := Box
  z := box
  z_bytes := by decide +kernel
  main _ all := handoff all ns
  main_eq := ⟨handoffLocals, handoffExit, .ret, .br11,
    fun p io t e => match e with
      | .br11 v => tailOf event.wait .ret p io t v
      | e => pure e,
    fun e => match e with
      | .ret v => pure v
      | _ => throw .panic,
    fun p => { (default : handoffLocals) with b := p }, handoffLocals.b,
    fun _ _ => by
      simp only [handoff, mainOf, tailOf, pure_bind]
      rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The protocol -/

/-- The `Box`'s layout, that of the `std.Thread` hand-off; it is block 0. The contended value is the
mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1. -/
abbrev lo : Layout := threadLo 0 emp mutex.c (by decide) eb

/-- The client's protocol. -/
noncomputable abbrev P : Proto Tgt Gh := proto lo (argProd argOf ⟨⟩)

/-- `main`'s part: the clock's state next to the plain mode. -/
abbrev Part (V : Clock → Int → Prop) : FAssn := timed (clockIn HasEnv.env V Timer.clk)

/-- **`main`'s `timedWait`** by the contract (`wp_cwaitTimeout`): `main` holds the mutex again and has the
clock's state, with a wake-up or with `error.Timeout`. No cancel request is ever pending. -/
theorem timedWait_wp {p q : Ptr} (hp : p = lo.WS.ptr) (hq : q = (L lo).ptr) (ns : BitVec 64)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hK : Part V rM)
    (hi : P.inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    P.WP 0 ((timedCond hv hV).waitTimeout p ⟨⟩ q ns) (fun r G' m' d' => d' < d ∧ m'.current = 0 ∧
      (r = .ok () ∨ r = .error "Timeout") ∧ ∃ rM' rL', Part V rM' ∧
        P.inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hr', h⟩ =>
      ⟨hd, hc', hr'.imp_right (Or.rec (fun ⟨_, _, h⟩ => h.elim) And.left), h⟩)
    (wp_cwaitTimeout (Lo := lo) (prodOf := argProd argOf ⟨⟩) (timedCond hv hV) rfl hp hq ⟨⟩ (gives (Lo := lo))
      (to := ns) trivial hK (fun _ _ _ _ _ _ _ => trivial) hi hc hr)

/-- `main` is out of the mutex, at `run`. -/
def Out (V : Clock → Int → Prop) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM, Part V rM ∧ P.inv (upd G 0 (gO rM { ph := .run })) m

include hv hV in
/-- **`receive`** with the timeout `ns`: the producer's 7, or `error.Timeout`. `main` is out of the
mutex and of the condition, so it can wait again. -/
theorem receive_wp {p : Ptr} (hp : p = lo.st.ptr) (ns : BitVec 64) {rM : Res} (hK : Part V rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hi : P.inv (upd G 0 (gO rM { ph := .run })) m) :
    P.WP 0 (receive p ns) (fun r G' m' _ =>
      (r = .ok 7 ∨ r = .error "Timeout") ∧ Out V G' m') G m d := by
  subst hp
  refine WP.mono ?_ ((code hv hV ns).receive_wp (b := 0) (V := emp) ⟨⟩ (fun _ h => h) (fun _ => timed_plain)
    (W := fun x => x = .ok () ∨ x = .error "Timeout")
    (fun hK hi hc hr => timedWait_wp hv hV rfl rfl ns hK hi hc hr) hK hi)
  rintro _ _ _ _ ⟨hr, h⟩
  exact ⟨hr.imp_right fun ⟨_, h, he⟩ => by subst h; simpa using he, h⟩

/-- The readings of the environment's clocks. -/
def readings (k : Clock) (v : Int) : Prop := ∃ i, v = HasEnv.env.clock k i

/-! ## The results -/

/-- Under premise OSK-03 two readings of the timer's clock are at most `2^64 - 10^9` ns apart. -/
theorem readings_fit (hf : HasEnv.env.ClockFits) : ElapsedFits readings Timer.clk := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ElapsedFits.fitsU64 _ _ _ (hf.reading rfl i) (hf.reading rfl j)

/-- The premises on the clocks hold together, and with them the results' two hypotheses. -/
theorem clocks_exist : ∃ e : Os.Env, e.ClockLt ∧ e.ClockFits ∧ ElapsedFits (@readings ⟨e⟩) Timer.clk :=
  let h := (Timer.steadyClock_osk .example).2
  ⟨_, h.1, h.2, @readings_fit ⟨_⟩ h.2⟩

/-- The program has no globals. -/
theorem no_globals : Mem.GlobalsFit [] := by decide

/-- The start memory has the clock's state, in the range of the environment's readings. -/
theorem clock_start (σ : Placement) :
    (Mem.ofGlobals σ []).Has (clockIn HasEnv.env readings Timer.clk) :=
  .clockIn (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ _).1) fun i _ => ⟨i, rfl⟩

section Results

variable (hF : ElapsedFits readings Timer.clk) (env : Zig.Env) (henv : env.spawn = .available)
  {σ₀ : Placement} {fuel : Nat} {o : Nat → Nat} (all : Bool) (ns : BitVec 64)

include hv hF henv

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s wait times out. -/
theorem handoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  (code hv hF ns).run_spec ⟨⟩ (gs := []) no_globals (fun _ h => h) (fun _ h => h) (fun _ h => h) .emp
    (clock_start σ₀) (fun hK hi hc hr => timedWait_wp hv hF rfl rfl ns hK hi hc hr) all env henv h

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no panic, no overflow. -/
theorem handoff_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run ≠ some (.error e) :=
  (code hv hF ns).run_safe ⟨⟩ (gs := []) no_globals (fun _ h => h) (fun _ h => h) (fun _ h => h) .emp
    (clock_start σ₀) (fun hK hi hc hr => timedWait_wp hv hF rfl rfl ns hK hi hc hr) all env henv he

omit hF in
/-- `handoff_spec` under the premises on the clocks: OSK-01 (`ClockLt`) and OSK-03 (`ClockFits`). -/
theorem handoff_spec_osk (hf : HasEnv.env.ClockFits) {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run = some (.ok (v, m))) :
    v = .ok 7 :=
  handoff_spec hv (readings_fit hf) env henv all ns h

omit hF in
/-- `handoff_safe` under the same premises. -/
theorem handoff_safe_osk (hf : HasEnv.env.ClockFits) {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run ≠ some (.error e) :=
  handoff_safe hv (readings_fit hf) env henv all ns he

end Results

end CondTimed.Client
