import Joins.StatesInv

/-!
# `joins.zig`: bodies whose paths meet, each walked once

The states where the paths meet are generated (`Joins/StatesInv.lean`).
-/

namespace Joins
open Zig Zig.FAssn

theorem clip_spec : ClipStmt := by
  intro p limit v hl
  unfold clip
  fsym

theorem mark_spec : MarkStmt := by
  intro h c val m x xs hx
  unfold mark
  fsym

theorem reserve_spec : ReserveStmt := by
  intro p n limit c hc
  unfold reserve
  fsym

theorem take_spec : TakeStmt := by
  intro h val x xs hx
  unfold take
  fsym

end Joins
