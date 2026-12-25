import CondCancel.ReceiveClient

/-!
# A claim beyond the contract of the cancelable wait: it must fail (check.sh)

`receive_never_canceled` says that `receive` gives 7 in every case. The rule of the wait also returns
`error.Canceled`, and in that case the claim is false: the walk's one open goal is `False`.
-/

namespace CondCancel.ReceiveClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Handoff CondCancel.Receive CondCancel.ReceiveSpec

variable [Ext] (F : IoFutexImpl Tgt) (hFc : F.CancelWord) (io : Receive.Io) (b : BlockId)

include hFc in
theorem receive_never_canceled {rM : Res} (hpl : rM.Plain)
    (hrdy : ReadyMain F io b) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : (P F io b).inv (upd G 0 (gO rM { ph := .run })) m) :
    (P F io b).WP 0 (receive (lo F io b).st.ptr io) (fun r _ _ _ => r = .ok 7) G m d := by
  fsym [receive_wp F hFc io b rfl hpl hrdy]

end CondCancel.ReceiveClient
