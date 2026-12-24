import EventReuse.TimedClient

/-!
# Claims beyond the contract of the event's wait with a timeout: they must fail (check.sh)

* `timeout_not_set` takes `error.Timeout` as "the event is not set": the round's task would not be past
  its `set`. The rule of the wait says only that the clock was at or past the deadline, so the walk's
  one open goal is the claim. It is false: `TimedRuns.lean`, `late_set_run`.
* `never_times_out` says that the wait returns `ok` or is canceled. The rule also returns
  `error.Timeout`, and in that case the walk's one open goal is that it is `error.Canceled`.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn EventReuse.Spec EventReuse.Reuse
open Zig.Handoff (timed)

variable [Ext] (F : IoFutexImpl Tgt) (hFt : F.TimedWord Io_Timeout TEnds)
  (V : Io_Clock → Int → Prop) (R : FAssn) (io : EventReuse.Io) [StructSite]
  (hT : (P io).Gives (timedEnv F hFt io))

include hT

theorem timeout_not_set {to : Io_Timeout} (hto : TOk V to) {rM : Res}
    (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    (P io).WP 0 (Io_Event_waitTimeout EV.ptr io to)
      (fun r G' _ _ => r = .error "Timeout" → ¬ (G' 1).2.Pst) G m d := by
  refine WP.mono (fun r G' m' d' h he => ?_)
    (wp_ewaitTimeout (taskOf := taskOf io) (ioEventTimed F hFt V R) io hT rfl (.inl ⟨rfl, rfl⟩) hto
      hK hi)
  obtain ⟨-, -, -, -, h⟩ := h
  subst he
  simp at h

theorem never_times_out {to : Io_Timeout} (hto : TOk V to) {rM : Res}
    (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    (P io).WP 0 (Io_Event_waitTimeout EV.ptr io to)
      (fun r _ _ _ => r = .ok () ∨ r = .error "Canceled") G m d := by
  simp only [timed_eq F hFt V R]
  fsym [wp_ewaitTimeout (taskOf := taskOf io) (ioEventTimed F hFt V R) io hT rfl (.inl ⟨rfl, rfl⟩) hto]

end EventReuse.Client
