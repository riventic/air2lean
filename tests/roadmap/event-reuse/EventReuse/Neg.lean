import EventReuse.Client

/-!
# A claim beyond the contract of the event: it must fail (check.sh)

`next_early` says that `main` reads both tasks' values after its first wait. The contract says only
that the first round's task has set the event: the walk's one open goal is `False`.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.EventRounds EventReuse.Spec

variable [Ext] (F : IoFutexImpl Tgt) (io : EventReuse.Io) [TlsSite]

theorem next_early (hF : ((twiceCode F).P io).Gives (F.Env slots io)) {rM : Res}
    (hK : Handoff.timed .emp rM) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hc : m.current = 0) (hi : ((twiceCode F).P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    ((twiceCode F).P io).WP 0 ((twiceCode F).next sPtr io) (fun r _ _ _ => r = 6#32) G m d := by
  fsym [(twiceCode F).next_wp io hF ((twiceCode F).waitPlain_ok io hF .emp)
    (.inl ⟨rfl, rfl⟩), Ph.val]

end EventReuse.Client
