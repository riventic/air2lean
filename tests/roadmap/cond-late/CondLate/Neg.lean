import CondLate.Client

/-!
# A claim beyond the contract of the condition: it must fail (check.sh)

`wait_once` says that `ready` is true after `main`'s first wait, so that `main` would need no loop. The
contract says only that `main` holds the mutex again: the walk's one open goal is the claim itself.
-/

namespace CondLate.Client

open Zig Zig.Conc Zig.Late CondLate.Spec CondLate.Cond

variable [Ext] (F : IoFutexImpl Tgt) (io : CondLate.Io) {b : BlockId} {V : FAssn}

theorem wait_once (hC : ((lateCode F).P₂ io b V).Gives (F.Env slots io)) {rM rL : Res}
    (hpl : rM.Plain) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hi : ((lateCode F).P₂ io b V).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 3).2.ph.hasR = false) :
    ((lateCode F).P₂ io b V).WP 0
      ((lateCode F).C.wait (((lateCode F).lo b V).WS.ptr) io ((lateCode F).lo b V).st.ptr)
      (fun _ G' _ _ => (G' 3).2.ph.hasR = true) G m d := by
  fsym [wp_cwait (Lo := (lateCode F).lo b V) (kidOf := (lateCode F).kidOf io) (lateCode F).C
    (lateCode F).hC.symm rfl rfl io hC hpl]

end CondLate.Client
