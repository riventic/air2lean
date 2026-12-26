import Items.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What items.zig's loops run on each item (P09, the sweep over slices)

`air2lean-invgen` reads the loops' invariants from these contracts (`--contract`): calls that take the item, or
fields of it, and the inner loop that clears a list. A contract says what it takes and what it leaves; the
loops that run it on the items of a slice are not named here.
-/

namespace Items

open Zig Zig.FAssn

/-- `add` adds to its cell. -/
theorem add_spec (p : Ptr) (n v : BitVec 32) :
    FTotalTriple (up (pts p 4 v)) (add p n) (fun _ => up (pts p 4 (addWrap v n))) := by
  fsym [add]

/-- `halve` halves its cell. -/
theorem halve_spec (p : Ptr) (v : BitVec 32) :
    FTotalTriple (up (pts p 4 v)) (halve p) (fun _ => up (pts p 4 (v / 2))) := by
  fsym [halve]

/-- `put` stores its number. -/
theorem put_spec (p : Ptr) (i v : BitVec 64) :
    FTotalTriple (up (pts p 8 v)) (put p i) (fun _ => up (pts p 8 i)) := by
  fsym [put]

/-- `need` wants a number that is not 0. -/
theorem need_spec (x : BitVec 32) : FTotalTriple ⟪x ≠ 0⟫ (need x) (fun _ => FAssn.emp) := by
  fsym [need]

/-- `within` reads the limit. -/
theorem within_spec (p : Ptr) (x v : BitVec 32) :
    FTotalTriple (up (pts p 4 v)) (within p x) (fun _ => up (pts p 4 v)) := by
  fsym [within]

/-- A node of the list: `next` at offset 0, the value at 8. -/
def node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The inner loop clears every value of the list from `it` on. -/
theorem clear_spec : ∀ (vs : List (BitVec 32)) (l : BitVec 64) (it : Option Ptr),
    FTotalTriple (listSeg node it none vs ⋆ plain) ((Zig.loop clearEach.loop20 clearEach.again20).run ⟨l, it⟩)
      (fun r => ⟪r = (.br19, ⟨l, none⟩)⟫ ⋆ (listSeg node it none (vs.map fun _ => 0) ⋆ plain))
  | [], l, it => by
    rw [Zig.loop_run]
    conv in StateT.run clearEach.loop20 _ => rw [clearEach.loop20]
    fsym [clearEach.again20.eq_def]
  | v :: vs, l, it => by
    rw [Zig.loop_run]
    conv in StateT.run clearEach.loop20 _ => rw [clearEach.loop20]
    fsym [clearEach.again20.eq_def, clear_spec vs]

end Items
