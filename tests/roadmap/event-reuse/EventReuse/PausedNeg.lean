import EventReuse.PausedClient

/-!
# Claims beyond the contract of the solver that waits between its steps: they must fail (check.sh)

* `never_capped` says that the solver ends with an answer or a timeout. The cap can run out first, so the
  one open goal is the claim at `capped`. It is false: `PausedRuns.lean`, `capped_run`.
* `event_set` takes the solver's return for the event: `main` would be past the wait of its round. The
  solver leaves `main` before that wait, so the one open goal is that the two places are one. It is false:
  `PausedRuns.lean`, `expired_run`.
-/

namespace EventReuse.PausedClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Budget Zig.EventRounds Zig.EventRounds.TwiceCode
open EventReuse.Spec EventReuse.Client EventReuse.Paused
open Zig.Handoff (timed)

theorem never_capped {κ σ : Type} {C : Model κ Io_Timestamp} {M : Model σ Bool} {deadline : Int}
    {c c' : κ} {x x' : σ} {cap : Nat} {v : Verdict} (h : Answer C M deadline c x cap (.ok v) c' x') :
    v ≠ .capped := by
  cases v with
  | solved => exact nofun
  | expired => exact nofun
  | capped => skip

variable [Ext] {F : IoFutexImpl Tgt} {κ σ : Type} [Nonempty κ]
  {C : Model κ Io_Timestamp} {M : Model σ Bool} {V : Int → Prop} (hFt : TimedWait C F V) {io : EventReuse.Io} {f : Ptr}
  {sv : Solver} {budget : Io_Duration} {cap : BitVec 32}

theorem event_set [TlsSite] (hv : 0 ≤ io.vtable.off)
    (hnow : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c)
      fun a => extCall (Ext.call2 f a.1 a.2))
    (hV : ∀ c t c', C.Step c t c' → V (nanos t))
    (hstep : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) fun a => extCall (Ext.call3 sv.step a))
    (hB : (IoTimeout.duration Io_Clock.awake budget.nanoseconds.toInt).OkLeft (clocks V))
    (henv : ((twiceCode F).P io).Gives (pausedEnv C hFt io)) (hrdy : ReadyPaused C io V F) {rM : Res}
    (hK : timed (held C M io f) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat} (hc : m.current = 0)
    (hi : ((twiceCode F).P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    ((twiceCode F).P io).WP 0 (solvePausedWithin io sv EV.ptr budget cap)
      (fun _ G' _ _ => (G' 0).2.ph = .s1) G m d := by
  refine WP.mono (fun _ G' _ _ _ => ?_)
    (within_main hFt hv hnow hV hstep hB henv hrdy (.inl ⟨rfl, rfl⟩) hK hc hi)

end EventReuse.PausedClient
