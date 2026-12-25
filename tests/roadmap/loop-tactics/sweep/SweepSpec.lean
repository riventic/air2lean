import Sweep.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What sweep.zig's loops run on each item (P09, the sweep)

`air2lean-invgen` reads the loops' invariants from these contracts (`--contract`): two calls, and the
inner loop that clears a list. A contract says what it takes and what it leaves; the loops that run it on
the items of an array are not named here. Where an item is handled in several ways, a specification says
what becomes of it (`fitted`).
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

/-- **What `fitAll` makes of a cell with a limit**: a value within the limit, and while the result `ok`
holds, the cell's own value or its half. The result may only fall. -/
def fitted : ItemSpec Bool (Ptr × BitVec 32) (BitVec 32) where
  before a v := up (pts a.1 4 v)
  after ok a v := FAssn.ex fun w : BitVec 32 =>
    ⟪w.toNat ≤ a.2.toNat ∧ (ok = true → w = v ∨ w = v / 2)⟫ ⋆ up (pts a.1 4 w)
  weaker ok ok' := ok' = true → ok = true
  weakens h _ _ := EUpd.of_imp fun _ ⟨w, hr⟩ =>
    ⟨w, sep_mono_left (fun _ hf => ⟨⟨hf.1.1, fun e => hf.1.2 (h e)⟩, hf.2⟩) hr⟩

end Sweep
