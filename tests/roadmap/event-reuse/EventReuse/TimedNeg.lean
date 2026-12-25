import EventReuse.TimedClient

/-!
# Claims beyond the contract of the event's wait with a timeout: they must fail (check.sh)

* `timeout_not_set` takes `error.Timeout` as "the event is not set": the round's task would not be past
  its `set`. The rule of the wait says only that the clock was at or past the deadline, so the walk's
  one open goal is the claim. It is false: `TimedRuns.lean`, `late_set_run`.
* `never_times_out` says that the wait returns `ok` or is canceled. The rule also returns
  `error.Timeout`, and in that case the walk's one open goal is that it is `error.Canceled`.
* `every_wait_ends` says that every wait can end by itself, also one without a timeout (`Ends` is
  always true), so that a client owes no liveness argument. The one open goal is that argument
  (`FEvent.SleepLive`). The claim is false: `TimedRuns.lean`, `alone_run`.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.EventRounds EventReuse.Spec
open Zig.Handoff (timed)

variable [Ext] (F : IoFutexImpl Tgt) (hFt : F.TimedWord Io_Timeout TEnds)
  (V : Io_Clock → Int → Prop) (R : FAssn) (io : EventReuse.Io) [TlsSite] {to : Io_Timeout}
  (hT : ((timedCode F hFt to).P io).Gives (timedEnv F hFt io)) (hrdy : ReadyMain F V R io)

include hT hrdy

theorem timeout_not_set (hto : TOk V to) {rM : Res}
    (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : ((timedCode F hFt to).P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    ((timedCode F hFt to).P io).WP 0 (Io_Event_waitTimeout EV.ptr io to)
      (fun r G' _ _ => r = .error "Timeout" → ¬ (G' 1).2.Pst) G m d := by
  refine WP.mono (fun r G' m' d' h he => ?_)
    (wp_ewaitTimeout (taskOf := (timedCode F hFt to).taskOf io) (ioEventTimed F hFt V R) io hT rfl
      (.inl ⟨rfl, rfl⟩) hto hK (fun G₁ m₁ r h => hrdy r h G₁ m₁) hi)
  obtain ⟨-, -, _, -, h⟩ := h
  subst he
  simp at h

theorem never_times_out (hto : TOk V to) {rM : Res}
    (hK : timed (clock V R io) rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : ((timedCode F hFt to).P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    ((timedCode F hFt to).P io).WP 0 (Io_Event_waitTimeout EV.ptr io to)
      (fun r _ _ _ => r = .ok () ∨ r = .error "Canceled") G m d := by
  simp only [timed_eq F hFt V R]
  fsym [wp_ewaitTimeout (taskOf := (timedCode F hFt to).taskOf io) (ioEventTimed F hFt V R) io hT rfl
    (.inl ⟨rfl, rfl⟩) hto (hrdy := fun G₁ m₁ r h => hrdy r h G₁ m₁)]

omit [TlsSite] hT hrdy in
theorem every_wait_ends (I : EventTimedImpl Tgt EventReuse.Io (TOk V) TEnds (TExpired V)) :
    ∃ J : EventTimedImpl Tgt EventReuse.Io (TOk V) (fun _ => True) (TExpired V),
      J.waitTimeout = I.waitTimeout :=
  ⟨{ I with
      wait_timeout_wp_resource := fun hE hcost _ hp t g hgx hgo hwx io hgv to hto G m d rR rF hC
          hplain hdis hpart hone hhb _ hrdy hi => by
        refine I.wait_timeout_wp_resource hE hcost hp t g hgx hgo hwx io hgv to hto G m d rR rF hC
          hplain hdis hpart hone hhb (fun _ => ?_) hrdy hi }, rfl⟩

end EventReuse.Client
