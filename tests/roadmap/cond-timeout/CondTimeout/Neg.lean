import CondTimeout.Client

/-!
# Claims beyond the contract of the wait with a timeout: they must fail (check.sh)

* `timeout_unsignaled` takes `error.Timeout` as "nobody signaled": the producer would be before its
  lock. The rule of the wait says only that the clock was at or past the deadline, so the walk's one
  open goal is the claim. It is false: `Runs.lean`, `absorbed_run` and `assume_run`.
* `never_times_out` says that `receive` gives 7 or is canceled. The rule also returns
  `error.Timeout`, and in that case the walk's one open goal is that it is `error.Canceled`.
-/

namespace CondTimeout.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondTimeout CondTimeout.Spec

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) {OkW : Io_Timeout → Prop}
  {V : IoClocks Io_Clock} {R : FAssn}
  (hFt : ∀ v, F.TimedWord Io_Timeout (fun to => to ≠ .none) OkW (clock V R v))
  (hokW : WaitOk V OkW) (io : CondTimeout.Io) (b : BlockId)

include hFc hokW in
theorem timeout_unsignaled {to : Io_Timeout} (hto : TOk V to)
    (hrdy : ReadyMain F hFt io b) {rM : Res} (hK : timed (clock V R io) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F hFt io b).WP 0 (receive (lo F hFt io b).st.ptr io to)
      (fun r G' _ _ => r = .error "Timeout" → (G' 1).2.ph = .lk) G m d := by
  refine WP.mono (fun r G' m' d' h he => ?_) (receive_wp F hFc hFt hokW io b rfl hto hrdy hK hi)
  obtain ⟨hr, -⟩ := h
  subst he
  simp at hr

include hFc hokW in
theorem never_times_out {to : Io_Timeout} (hto : TOk V to)
    (hrdy : ReadyMain F hFt io b) {rM : Res} (hK : timed (clock V R io) rM)
    {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F hFt io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F hFt io b).WP 0 (receive (lo F hFt io b).st.ptr io to)
      (fun r _ _ _ => r = .ok 7 ∨ r = .error "Canceled") G m d := by
  fsym [receive_wp F hFc hFt hokW io b rfl hto hrdy hK]

end CondTimeout.Client
