import CondTimed.Client

/-!
# Claims beyond the contract of `Thread.Condition.timedWait`: they must fail (check.sh)

* `timeout_unsignaled` takes `error.Timeout` as "nobody signaled": the producer would be before its
  lock. The rule of the wait says nothing about the producer there, so the walk's one open goal is the
  claim. It is false: `Runs.lean`, `assume_run`.
* `never_times_out` says that `receive` gives 7. The rule also returns `error.Timeout`, and the walk's
  one open goal is that it is 7. It is false: `Runs.lean`, `timeout_run`.
-/

namespace CondTimed.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff Zig.Os CondTimed CondTimed.Spec

variable [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt) (hV : ElapsedFits V Timer.clk)

include hv hV in
theorem timeout_unsignaled (ns : BitVec 64) {rM : Res} (hK : Part V rM) {G : ThreadId → Gh} {m : Mem}
    {d : Nat} (hi : P.inv (upd G 0 (gO rM { ph := .run })) m) :
    P.WP 0 (receive lo.st.ptr ns) (fun r G' _ _ => r = .error "Timeout" → (G' 1).2.ph = .lk) G m d := by
  refine WP.mono (fun r G' m' d' h he => ?_) (receive_wp hv hV rfl ns hK hi)
  subst he

include hv hV in
theorem never_times_out (ns : BitVec 64) {rM : Res} (hK : Part V rM) {G : ThreadId → Gh} {m : Mem}
    {d : Nat} (hi : P.inv (upd G 0 (gO rM { ph := .run })) m) :
    P.WP 0 (receive lo.st.ptr ns) (fun r _ _ _ => r = .ok 7) G m d := by
  refine WP.mono (fun r G' m' d' h => ?_) (receive_wp hv hV rfl ns hK hi)
  obtain ⟨rfl | rfl, -⟩ := h
  · rfl

end CondTimed.Client
