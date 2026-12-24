import EventReuse.Client

/-!
# A claim beyond the contract of the event: it must fail (check.sh)

`next_early` says that `main` reads both tasks' values after its first wait. The contract says only
that the first round's task has set the event: the walk's one open goal is `False`.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn EventReuse.Spec EventReuse.Reuse

variable [Ext] (F : IoFutexImpl Tgt) (io : EventReuse.Io) [StructSite]

theorem next_early (hF : (P io).Gives (F.Env slots io)) {rM : Res} (hpl : rM.Plain)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} (hi : (P io).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    (P io).WP 0 (next sPtr io) (fun r _ _ _ => r = 6#32) G m d := by
  fsym [next_wp F io hF (.inl ⟨rfl, rfl⟩), Ph.val]

end EventReuse.Client
