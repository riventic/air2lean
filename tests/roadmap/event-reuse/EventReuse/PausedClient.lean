import EventReuse.Paused
import EventReuse.TimedClient

/-!
# A client whose budgeted solver works in the pauses of its wait (C04, C14)

`twicePaused` of `event_reuse.zig` is `twice` with a budgeted solver first in each round, which waits on
the round's event between its steps (`solvePaused`). Whatever the solver returns, `main` then waits for
the event without a deadline. `twicePaused_spec`: the result is 36 under every schedule.
`twicePaused_safe`: no schedule gives an error (no race, no deadlock, no failed assertion, no overflow).

They hold for **every solver and every clock** that meet their contracts (`Paused.lean`), every
implementation of the futex contract that is ready for `main`'s waits, every budget without overflow and
every cap. So an expired budget, a cancelation request, and a set that races with the deadline lose
neither the event nor the solver's state.

The proof is `TwiceCode`'s (`Proofs/Shared/EventRounds`), with `solvePaused_wp` for the first part of the
round's wait.
-/

namespace EventReuse.PausedClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Budget Zig.EventRounds Zig.EventRounds.TwiceCode
open EventReuse.Spec EventReuse.Client EventReuse.Paused
open Zig.Handoff (timed timed_plain)

variable [Ext] (F : IoFutexImpl Tgt)

/-- `twicePaused`'s generated code (`TwiceCode`): `twice` with the solver `sv` first in each round. -/
def pausedCode (sv : Solver) (budget : Io_Duration) (cap : BitVec 32) : TwiceCode Tgt EventReuse.Io :=
  { twiceCode F with
    wait := fun p io => do
      let q ← callMC (ptrProject p (·.add 4))
      let _ ← callC (solvePausedWithin io sv q budget cap)
      let q ← callMC (ptrProject p (·.add 4))
      callC ((ioEvent F).wait q io)
    next := fun p io => nextPaused p io sv budget cap
    next_eq := ⟨nextPausedLocals, nextPausedExit, inferInstance, .ret, _, fun _ _ => by
      simp only [nextPaused, nextOf, bind_assoc, pure_bind]
      refine congrArg (fun k => StateT.run' (callMC _ >>= k) _ >>= _) (funext fun q => ?_)
      refine congrArg (callC _ >>= ·) (funext fun r => ?_)
      cases r <;> rfl, fun _ => rfl⟩
    main := fun io => twicePaused io sv budget cap
    main_eq := ⟨twicePausedLocals, twicePausedExit, .ret, .br21,
      fun p io x t e => match e with
        | .br21 u => tailOf (fun p io => nextPaused p io sv budget cap) .ret p io x t u
        | e => pure e,
      fun e => match e with
        | .ret v => pure v
        | _ => throw .panic,
      fun p => { (default : twicePausedLocals) with b := p }, twicePausedLocals.b,
      fun _ => by simp only [twicePaused, mainOf, tailOf, pure_bind]; rfl,
      fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ }

variable {F} {κ σ : Type} (C : Model κ Io_Timestamp) (M : Model σ Bool) {V : Int → Prop}
  (hFt : TimedWait C F V) (io : EventReuse.Io) (f : Ptr)

/-- What `main` holds through its waits: the clock and the solver, each in some state. -/
def held : FAssn := FAssn.ex fun c => FAssn.ex fun x => owned C M io f c x

/-- `F` is ready for a wait of `main` that a request can end, whatever state the clock is in, at every
state of the protocol (`IoFutexImpl.Ready`). -/
def ReadyPaused (V : Int → Prop) (F : IoFutexImpl Tgt) [TlsSite] : Prop :=
  ∀ c r, timed (clock (clocks V) (waiting C c) io) r → F.ReadyAt L ((twiceCode F).P io) 0 r

/-- The site of a run from the globals `gs`: the program has no `threadlocal` global. -/
abbrev pausedSite (gs : List (Array Byte × Nat × BlockKind)) : TlsSite :=
  { b := gs.length, env := pausedEnv C hFt io, tls := Mem.mainIds [] }

variable {C M io f} {sv : Solver} {budget : Io_Duration} {cap : BitVec 32}
  (hv : 0 ≤ io.vtable.off)
  (hnow : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c)
    fun a => extCall (Ext.call2 f a.1 a.2))
  (hV : ∀ c t c', C.Step c t c' → V (nanos t))
  (hstep : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) fun a => extCall (Ext.call3 sv.step a))
  (hB : (IoTimeout.duration Io_Clock.awake budget.nanoseconds.toInt).OkLeft (clocks V))

section Walk

variable [TlsSite] (henv : ((twiceCode F).P io).Gives (pausedEnv C hFt io)) [Nonempty κ]
  (hrdy : ReadyPaused C io V F)

include hv hnow hV hstep hB henv hrdy

/-- The solver in `main`'s round: `main` is before its wait again, with the clock and the solver. -/
theorem within_main {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res} (hK : timed (held C M io f) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hc : m.current = 0)
    (hi : ((twiceCode F).P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    ((twiceCode F).P io).WP 0 (solvePausedWithin io sv EV.ptr budget cap) (fun _ G' m' d' =>
      d' ≤ d ∧ m'.current = 0 ∧ ∃ rM', timed (held C M io f) rM' ∧
        ((twiceCode F).P io).inv (upd G' 0 (gO rM' { ph := q₀ })) m') G m d := by
  have hm₀ : q₀.isMain = true := by rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨rR, rF, hdis, rfl, ⟨c, x, hR⟩, hpl⟩ := hK
  refine WP.mono ?_ (solvePausedWithin_wp (E := E) hv hnow hV hstep hFt fitsE rfl
    (g := gO (rsum rR rF) { ph := q₀ }) rfl rfl (fun _ => hm₀) henv (fun _ _ _ hi => ewait_ok hi) hrdy hB
    ⟨rR, rF, hdis, rfl, hR, hpl⟩ hc hi)
  rintro _ G' m' d' ⟨hd, hc', _, _, c', x', r', -, -, ⟨rR', rF', hdis', he, hR', hpl'⟩, hi'⟩
  exact ⟨hd, hc', r', ⟨rR', rF', hdis', he, ⟨c', x', hR'⟩, hpl'⟩, hi'⟩

/-- **The obligation of a round's wait**: the solver, then the event's own wait. -/
theorem wait_ok {σ' : Type} {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res} (hK : timed (held C M io f) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (s : σ')
    (hc : m.current = 0) (hi : ((twiceCode F).P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    ((twiceCode F).P io).WP 0 (((pausedCode F sv budget cap).wait sPtr io).run s) (fun r G' m' _ =>
      r = ((), s) ∧ m'.current = 0 ∧ ∃ rM', timed (held C M io f) rM' ∧
        ((twiceCode F).P io).inv (upd G' 0 (gO rM' { ph := q₁ })) m') G m d := by
  unfold pausedCode
  fsym [WP.liftMem_pure (projI (taskOf := (twiceCode F).taskOf io) _ _) rfl,
    within_main hFt hv hnow hV hstep hB henv hrdy hq,
    wp_ewait (taskOf := (twiceCode F).taskOf io) (ioEvent F) io (fun _ _ hi => pausedEnv_futex hFt (henv hi)) rfl hq,
    timed_plain]

end Walk

/-! ## The results, for every `Io`, clock and solver -/

section Results

variable [Nonempty κ] (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (pausedEnv C hFt io))
  (hK : (Mem.ofGlobals σ₀ gs).Has (held C M io f))
  (hrdy : letI := pausedSite C hFt io gs; ReadyPaused C io V F)

include hv hnow hV hstep hB henv hfit hE hK hrdy

set_option maxHeartbeats 1600000 in
/-- **`twicePaused` gives 36 under every schedule**, whatever the solver and the clock do. -/
theorem twicePaused_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (twicePaused io sv budget cap) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 36 :=
  (pausedCode F sv budget cap).run_spec io hfit (fun _ => pausedEnv_futex hFt) (fun _ => pausedEnv_futex hFt) hE hK
    (letI := pausedSite C hFt io gs; wait_ok hFt hv hnow hV hstep hB gives hrdy) env henv h

set_option maxHeartbeats 1600000 in
/-- **No run of `twicePaused` gives an error**: no data race, no deadlock, no failed assertion, no
overflow. -/
theorem twicePaused_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twicePaused io sv budget cap) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  (pausedCode F sv budget cap).run_safe io hfit (fun _ => pausedEnv_futex hFt) (fun _ => pausedEnv_futex hFt) hE hK
    (letI := pausedSite C hFt io gs; wait_ok hFt hv hnow hV hstep hB gives hrdy) env henv he

end Results

end EventReuse.PausedClient
