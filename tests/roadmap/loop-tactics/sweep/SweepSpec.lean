import Sweep.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What sweep.zig's loops run on each item (P09, the sweep)

`air2lean-invgen` reads the loops' invariants from these contracts (`--contract`): two calls, and the
inner loop that clears a list. A contract says what it takes and what it leaves; the loops that run it on
the items of an array are not named here.
-/

namespace Sweep

open Zig Zig.FAssn

/-- `add` adds to its cell. -/
theorem add_spec (p : Ptr) (n v : BitVec 32) :
    FTotalTriple (up (pts p 4 v)) (add p n) (fun _ => up (pts p 4 (addWrap v n))) := by
  fsym [add]

/-- `halve` halves its cell. -/
theorem halve_spec (p : Ptr) (v : BitVec 32) :
    FTotalTriple (up (pts p 4 v)) (halve p) (fun _ => up (pts p 4 (v / 2))) := by
  fsym [halve]

/-- A node of the list: `next` at offset 0, the value at 8. -/
def node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The inner loop clears every value of the list from `it` on. -/
theorem clear_spec : ∀ (vs : List (BitVec 32)) (l : BitVec 64) (it : Option Ptr),
    FTotalTriple (listSeg node it none vs ⋆ plain) ((Zig.loop clearAll.loop17 clearAll.again17).run ⟨l, it⟩)
      (fun r => ⟪r = (.br16, ⟨l, none⟩)⟫ ⋆ (listSeg node it none (vs.map fun _ => 0) ⋆ plain))
  | [], l, it => by
    rw [Zig.loop_run]
    conv in StateT.run clearAll.loop17 _ => rw [clearAll.loop17]
    fsym [clearAll.again17.eq_def]
  | v :: vs, l, it => by
    rw [Zig.loop_run]
    conv in StateT.run clearAll.loop17 _ => rw [clearAll.loop17]
    fsym [clearAll.again17.eq_def, clear_spec vs]

end Sweep
