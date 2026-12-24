import CondCancel.ReceiveClient

/-!
# Claims beyond the contract of the cancelable wait: they must fail (check.sh)

Each theorem's proof is that of its `ReceiveClient` counterpart, and stops at a goal that is false.

* `receive_never_canceled`: `receive` gives 7 in every case. The rule of the wait also returns
  `error.Canceled`, so the walk's open goal is `Except.error "Canceled" = Except.ok 7`.
* `receive_keeps_mutex`: `receive` returns with the mutex held. It is out of it in both cases.
-/

namespace CondCancel.ReceiveClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondCancel.Receive CondCancel.ReceiveSpec

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) (io : Receive.Io) (b : BlockId)

include hFc in
theorem receive_never_canceled {rM : Res} (hpl : rM.Plain) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F io b).WP 0 (receive (lo F io b).st.ptr io) (fun r _ _ _ => r = .ok 7) G m d := by
  fsym [receive_wp F hFc io b rfl hpl]

include hFc in
theorem receive_keeps_mutex {rM : Res} (hpl : rM.Plain) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F io b).WP 0 (receive (lo F io b).st.ptr io) (fun _ G' m' _ =>
      ∃ rL, (P F io b).inv (upd G' 0 (gH rM rL { ph := .run })) m') G m d := by
  fsym [receive_wp F hFc io b rfl hpl]

end CondCancel.ReceiveClient
