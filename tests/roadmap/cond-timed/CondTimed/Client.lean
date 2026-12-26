import CondTimed.Spec
import Proofs.Shared.Handoff.ThreadCode
import ZigLean.Sep.Os.EnvHostThread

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

The proof uses the contracts of the sync objects only: `CondTimedImpl` for `timedWait`, `CondImpl`,
`MutexImpl` and `EventImpl` for the others (`Base.lean`, `Spec.lean`). The protocol and its steps are the
hand-off's (`Proofs/Shared/Handoff/`): `main` stays at `run` from its spawn to its last unlock, through
a wait that timed out and the second registration.
-/

namespace CondTimed.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff Zig.Os CondTimed CondTimed.Spec

variable [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)

/-- The translation's `bool`, of `ready`. -/
abbrev eb : BoolEnc := .loose

/-- The `Box`'s layout, that of the `std.Thread` hand-off; it is block 0. The contended value is the
mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1. -/
abbrev lo : Layout := threadLo 0 emp mutex.c (by decide) eb

/-- The producer's argument. -/
def prodOf : Tgt → Option Ptr
  | .producer (p, _) => some p

/-- The client's protocol. -/
abbrev P : Proto Tgt Gh := proto lo prodOf

/-- `main`'s part: the clock's state next to the plain mode. -/
abbrev Part (V : Clock → Int → Prop) : FAssn := timed (clockIn HasEnv.env V Timer.clk)

/-- The sync functions that the client calls are their contracts' operations. -/
theorem ops_eq :
    Thread_Mutex_lock = (fun p => mutex.lock p ⟨⟩) ∧ Thread_Mutex_unlock = (fun p => mutex.unlock p ⟨⟩) ∧
    Thread_Condition_timedWait = (fun p q ns => (timedCond hv hV).waitTimeout p ⟨⟩ q ns) ∧
    Thread_Condition_wait = (fun p q => cond.wait p ⟨⟩ q) ∧
    Thread_Condition_signal = (fun p => cond.signal p ⟨⟩) ∧
    Thread_Condition_broadcast = (fun p => cond.broadcast p ⟨⟩) ∧
    Thread_ResetEvent_set = (fun p => event.set p ⟨⟩) ∧
    Thread_ResetEvent_wait = (fun p => event.wait p ⟨⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! What the walks take of the implementations besides their contracts: the condition is for the mutex's
contended value, and none asks for an environment. -/

theorem c_mutex : lo.c = mutex.c := rfl
theorem c_cond : lo.c = Spec.cond.c := rfl
theorem env_mutex : P.Gives (mutex.env ⟨⟩) := gives (Lo := lo)
theorem env_cond : P.Gives (Spec.cond.env ⟨⟩) := gives (Lo := lo)
theorem env_event : P.Gives (event.env ⟨⟩) := gives (Lo := lo)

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
    (wp_cwaitTimeout (Lo := lo) (prodOf := prodOf) (timedCond hv hV) rfl hp hq ⟨⟩ (gives (Lo := lo))
      (to := ns) trivial hK (fun _ _ _ _ _ _ _ => trivial) hi hc hr)

/-- The clock's state at the start. -/
theorem clock_start (hr : ∀ i, V Timer.clk (HasEnv.env.clock Timer.clk i)) {r : Res}
    (h : (clockOwn 0 ⋆ plain) r) : (clockIn HasEnv.env V Timer.clk ⋆ plain) r :=
  sep_mono_left (fun _ h => ⟨0, sep_lift.2 ⟨fun i _ => hr i, h⟩⟩) h

attribute [local irreducible] mutex Spec.cond event timedCond clockIn

/-! ## The producer -/

include hv hV in
/-- **The producer**: from its start at `lk` to its end. -/
theorem producer_wp (all : Bool) (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : P.inv (upd G 1 (gO rp { ph := .lk })) m) (_ : m.current = 1) :
    P.WP 1 (producer lo.st.ptr all) (fun _ G' m' _ => m'.current = 1 ∧
      P.inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  unfold producer
  simp only [ops_eq hv hV]
  fsym [WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    wp_lockP (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex hp,
    wp_unlockP (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex hp,
    wp_signal (Lo := lo) (prodOf := prodOf) cond rfl ⟨⟩ env_cond hp,
    wp_broadcast (Lo := lo) (prodOf := prodOf) cond rfl ⟨⟩ env_cond hp,
    wp_set (Lo := lo) (prodOf := prodOf) event rfl ⟨⟩ env_event hp,
    (fitsL (Lo := lo) (prodOf := prodOf)).wp_hold (g' := fun r => gH rp r { ph := .v7 }),
    (fitsL (Lo := lo) (prodOf := prodOf)).wp_hold (g' := fun r => gH rp r { ph := .rdy }),
    U_storeHeld (Lo := lo), vOf, Ph.hasV, Ph.hasR]

theorem dispatch_producer (p : Ptr) (all : Bool) :
    dispatch (.producer (p, all)) = (fun _ => ()) <$> producer p all :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (producer p all)

include hv hV in
/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : P.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g) (hi : P.inv G m) :
    P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  obtain ⟨p, all⟩ := tgt
  obtain rfl : p = lo.st.ptr := Option.some.inj hp
  rw [dispatch_producer]
  refine WP.map (WP.mono ?_ (producer_wp hv hV all G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hi'

/-! ## The receivers -/

/-- Both receivers' loop invariant: `main` holds the mutex at `run`, and the clock's state. -/
def loopInv (V : Clock → Int → Prop) {σ : Type} (_ : σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) :
    Prop :=
  m.current = 0 ∧ ∃ rM rL, Part V rM ∧ P.inv (upd G 0 (gH rM rL { ph := .run })) m

/-- `main` holds the mutex and read `ready = true`. -/
def Ready (V : Clock → Int → Prop) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM rL, Part V rM ∧ P.inv (upd G 0 (gH rM rL { ph := .run })) m ∧
    (G 1).2.ph.hasR = true

/-- `main` is out of the mutex, at `run`. -/
def Out (V : Clock → Int → Prop) (G : ThreadId → Gh) (m : Mem) : Prop :=
  m.current = 0 ∧ ∃ rM, Part V rM ∧ P.inv (upd G 0 (gO rM { ph := .run })) m

/-- `receive`'s loop ends with `ready`, or with `error.Timeout` and out of the mutex. -/
def loopPost (V : Clock → Int → Prop) (r : receiveExit × receiveLocals) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = .br4 ∧ Ready V G m ∨ r.1 = .ret (.error "Timeout") ∧ Out V G m

/-- `receiveUntimed`'s loop ends with `ready`. -/
def loopPostU (V : Clock → Int → Prop) (r : receiveUntimedExit × receiveUntimedLocals)
    (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = .br3 ∧ Ready V G m

include hv hV in
theorem receive_body (ns : BitVec 64) (s : receiveLocals) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : loopInv V s G m d) :
    P.WP 0 ((receive.loop5 lo.st.ptr ns).run s) (fun r G' m' d' =>
      if receive.again5 r.1 then loopInv V r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : receiveLocals) => 0) s)
      else loopPost V r G' m' d') G m d := by
  obtain ⟨hc, rM, rL, hK, hi⟩ := h
  unfold receive.loop5
  simp only [ops_eq hv hV]
  fsym [WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := lo) (prodOf := prodOf)).wp_tick_plain,
    wp_holdRun (Lo := lo) (prodOf := prodOf),
    timedWait_wp hv hV rfl rfl ns,
    wp_unlockRun (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex,
    timed_plain, receive.again5, loopInv, loopPost, Ready, Out]

include hv hV in
theorem receiveU_body (s : receiveUntimedLocals) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : loopInv V s G m d) :
    P.WP 0 ((receiveUntimed.loop4 lo.st.ptr).run s) (fun r G' m' d' =>
      if receiveUntimed.again4 r.1 then loopInv V r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : receiveUntimedLocals) => 0) s)
      else loopPostU V r G' m' d') G m d := by
  obtain ⟨hc, rM, rL, hK, hi⟩ := h
  unfold receiveUntimed.loop4
  simp only [ops_eq hv hV]
  fsym [WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    (fitsL (Lo := lo) (prodOf := prodOf)).wp_tick_plain,
    wp_holdRun (Lo := lo) (prodOf := prodOf),
    wp_cwait (Lo := lo) (prodOf := prodOf) cond c_cond rfl rfl ⟨⟩ env_cond (timed_plain hK),
    timed_plain, receiveUntimed.again4, loopInv, loopPostU, Ready]

include hv hV in
/-- **`receive`** with the timeout `ns`: the producer's 7, or `error.Timeout`. `main` is out of the
mutex and of the condition, so it can wait again. -/
theorem receive_wp {p : Ptr} (hp : p = lo.st.ptr) (ns : BitVec 64) {rM : Res} (hK : Part V rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hi : P.inv (upd G 0 (gO rM { ph := .run })) m) :
    P.WP 0 (receive p ns) (fun r G' m' _ =>
      (r = .ok 7 ∨ r = .error "Timeout") ∧ Out V G' m') G m d := by
  subst hp
  unfold receive
  simp only [ops_eq hv hV]
  fsym [WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    wp_lockM (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex (timed_plain hK),
    WP.loop _ _ (loopInv V) (fun _ => 0) (loopPost V) (receive_body hv hV ns),
    wp_holdRun (Lo := lo) (prodOf := prodOf), vOf_ready,
    wp_unlockRun (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex, timed_plain,
    loopInv, loopPost, Ready, Out]

include hv hV in
/-- **`receiveUntimed`**: the producer's 7. -/
theorem receiveU_wp {p : Ptr} (hp : p = lo.st.ptr) {rM : Res} (hK : Part V rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hi : P.inv (upd G 0 (gO rM { ph := .run })) m) :
    P.WP 0 (receiveUntimed p) (fun r G' m' _ => r = 7 ∧ Out V G' m') G m d := by
  subst hp
  unfold receiveUntimed
  simp only [ops_eq hv hV]
  fsym [WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    wp_lockM (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex (timed_plain hK),
    WP.loop _ _ (loopInv V) (fun _ => 0) (loopPostU V) (receiveU_body hv hV),
    wp_holdRun (Lo := lo) (prodOf := prodOf), vOf_ready,
    wp_unlockRun (Lo := lo) (prodOf := prodOf) mutex c_mutex rfl ⟨⟩ env_mutex, timed_plain,
    loopInv, loopPostU, Ready, Out]

/-! ## `main` -/

attribute [local irreducible] receive receiveUntimed

/-- The `Box`'s start value, which `main` stores. The mutex is one word on each target, under other field
names. -/
abbrev box : Box :=
  { m := ⟨⟨⟨0#32⟩⟩⟩,
    c := { impl := { state := { raw := 0#32 }, epoch := { raw := 0#32 } } },
    done := { impl := { state := { raw := 0#32 } } }, v := 0#32, ready := false }

theorem box_bytes : Enc.encode box = ThreadHandoffCode.box0 eb := by decide +kernel

/-- The readings of the environment's clocks. -/
def readings (k : Clock) (v : Int) : Prop := ∃ i, v = HasEnv.env.clock k i

include hv hV in
/-- **`main`**, from the start memory, with the clock's state. -/
theorem main_wp (hr : ∀ i, V Timer.clk (HasEnv.env.clock Timer.clk i)) {σ₀ : Placement} {m₀ : Mem}
    (hm₀ : m₀ = mem0 σ₀) (all : Bool) (ns : BitVec 64) (d : Nat) :
    P.WP 0 (handoff all ns) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨r, ho, hr₀, hth⟩ := FOwned.start0_env (k := .clock) (m := m₀) (σ := σ₀) 0 hm₀
  have hat : m₀.atomics = #[] := by rw [hm₀]; exact Mem.ofGlobals_atomics _ _
  have hq : m₀.waiters = #[] := by rw [hm₀]; exact Mem.ofGlobals_waiters _ _
  have hb : m₀.blocks.size = 0 := by rw [hm₀]; exact Mem.ofGlobals_size _ _
  have hpl : (clockIn HasEnv.env V Timer.clk ⋆ plain) (upd (fun _ => rnil) 0 r 0) := by
    rw [upd_self]; exact clock_start hr hr₀
  have hG : Backdrop lo.env rnil := .nil
  clear hm₀ hr₀
  have hzB : (Enc.encode box).size = 24 := by rw [box_bytes]; exact ThreadHandoffCode.box0_size eb
  obtain ⟨hs, hW, hC, hV', hVx, hR⟩ := ThreadHandoffCode.bs0_facts eb
  unfold handoff
  simp only [ops_eq hv hV]
  fsym [inv_of_box_part (Lo := lo) (prodOf := prodOf) (Q := clockIn HasEnv.env V Timer.clk ⋆ plain)
      hG (hs := hs)
      (hc := ⟨rfl, rfl, rfl, rfl⟩) (hW := hW) (hC := hC) (hV' := hV') (hV := hVx) (hR := hR)
      (hIo := fun h => absurd h (by show ¬ (0 = 16); decide)),
    inv_spawn (Lo := lo) (prodOf := prodOf),
    WP.liftMem_pure (projI (Lo := lo) (prodOf := prodOf) _ _) rfl,
    receive_wp hv hV rfl, receiveU_wp hv hV rfl,
    wp_ewaitRun (Lo := lo) (prodOf := prodOf) event rfl ⟨⟩ env_event, timed_plain, timed_start, plain_intro,
    wp_join (Lo := lo) (prodOf := prodOf), StructLo.BlkOk.freeable,
    StructLo.BlkOk.of_blocks, allConsumed_of_threads, prodOf, box_bytes, Out, hb]

/-! ## The results -/

/-- Under premise OSK-03 two readings of the timer's clock are at most `2^64 - 10^9` ns apart. -/
theorem readings_fit (hf : HasEnv.env.ClockFits) : ElapsedFits readings Timer.clk := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact ElapsedFits.fitsU64 _ _ _ (hf.reading rfl i) (hf.reading rfl j)

/-- The premises on the clocks hold together, and with them the results' two hypotheses. -/
theorem clocks_exist : ∃ e : Os.Env, e.ClockLt ∧ e.ClockFits ∧ ElapsedFits (@readings ⟨e⟩) Timer.clk :=
  let h := (Timer.steadyClock_osk .example).2
  ⟨_, h.1, h.2, @readings_fit ⟨_⟩ h.2⟩

section Results

variable (hF : ElapsedFits readings Timer.clk) (env : Zig.Env) (henv : env.spawn = .available)
  {σ₀ : Placement} {fuel : Nat} {o : Nat → Nat} (all : Bool) (ns : BitVec 64)

include hv hF henv

/-- **`handoff` gives 7 under every schedule**, whether or not `main`'s wait times out. -/
theorem handoff_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run = some (.ok (v, m))) :
    v = .ok 7 := by
  obtain ⟨_, _, h, -⟩ := P.run_sound env (Proto.of_available henv) dispatch G0
    (dispatch_wp hv hF) (fun _ _ _ _ _ hq => hq.2) (by rw [mem0, Mem.ofGlobals_threads]; rfl)
    (main_wp hv hF (fun i => ⟨i, rfl⟩) rfl all ns) h
  exact h

/-- **No run of `handoff` gives an error**: no data race, no deadlock, no panic, no overflow. -/
theorem handoff_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (handoff all ns) (mem0 σ₀)).run ≠ some (.error e) :=
  P.run_safe env (Proto.of_available henv) dispatch G0 rfl (dispatch_wp hv hF)
    (fun _ _ _ _ hq => hq.2) (by rw [mem0, Mem.ofGlobals_threads]; rfl)
    (main_wp hv hF (fun i => ⟨i, rfl⟩) rfl all ns) he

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
