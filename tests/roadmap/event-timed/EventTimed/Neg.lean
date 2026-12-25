import EventTimed.Client

/-!
# Claims beyond the contract of `Thread.ResetEvent.timedWait` and of its client: they must fail (check.sh)

* `timeout_not_set` takes `error.Timeout` as "nobody set the event". The rule gives nothing about the
  event there, so the one open goal is the claim. It is false: `Runs.lean`, `late_set_run`.
* `never_times_out` says that the wait returns `ok`. The one open goal is that `error.Timeout` is `ok`.
  It is false: `Runs.lean`, `timeout_run`.
* `once_never_late` says that `once` finds the event set only if its wait returned. The one open goal is
  that 2 is 0 or 3. It is false: `Client.lean`, `results_reached`.
-/

namespace EventTimed.Neg

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Os EventTimed EventTimed.Spec

variable [HasEnv] {V : Clock → Int → Prop} {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g : γ} {rR rF : Res}

theorem timeout_not_set (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)
    (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    (hwx : E.wx g) (ns : BitVec 64) (hK : clockIn HasEnv.env V Timer.clk rR) (hF : rF.Plain)
    (hd : FHeap.Disjoint rR.heap rF.heap) (hg : L.part g = rsum rR rF) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_ResetEvent_timedWait E.W.ptr ns)
      (fun x _ m' _ => x = .error "Timeout" → ¬ E.IsSet m') G m d := by
  refine WP.mono (fun x G' m' d' h hx => ?_)
    (eventTimedCode.twait_wp hE hcost hv hV rfl hF hgx hgo hwx hK hd hg G m d hone hhb hi)
  obtain ⟨-, -, h, -⟩ := h
  subst hx
  simp [ThreadEventTimedCode.TimedPost] at h

theorem never_times_out (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)
    (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    (hwx : E.wx g) (ns : BitVec 64) (hK : clockIn HasEnv.env V Timer.clk rR) (hF : rF.Plain)
    (hd : FHeap.Disjoint rR.heap rF.heap) (hg : L.part g = rsum rR rF) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_ResetEvent_timedWait E.W.ptr ns) (fun x _ _ _ => x = .ok ()) G m d := by
  refine WP.mono (fun x G' m' d' h => ?_)
    (eventTimedCode.twait_wp hE hcost hv hV rfl hF hgx hgo hwx hK hd hg G m d hone hhb hi)
  obtain ⟨-, -, ⟨h, -⟩ | h, -⟩ := h
  · exact h
  · subst h
    simp

theorem once_never_late (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)
    (inRange : ∀ i, V Timer.clk (HasEnv.env.clock Timer.clk i)) (env : Zig.Env)
    (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} (ns : BitVec 64)
    {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (once ns) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 3 := by
  rcases Client.once_spec hv hV inRange env henv ns h with rfl | rfl | rfl <;> simp

end EventTimed.Neg
