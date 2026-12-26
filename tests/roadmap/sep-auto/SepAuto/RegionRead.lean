import ZigLean.Sep.Fsym.AutoAll

/-!
# The items of a slice in a region, and a pointer against an integer address

`Zig.readSlice` over a region that holds the items' encodings (`regionReadSlice`): the caller gets the items
and keeps the region, for items of any size. The order of a pointer into a block and an integer address
(`ptrLe_int_left`, `ptrLe_int_right`): the aliasing check of an empty copy. Rejected: a slice with a length
other than the region's, and other items.
-/

namespace SepAuto.RegionRead

open Zig Zig.FAssn

/-- The items of a `[]const u32`. -/
theorem read_items {s : Slice} {vs : Array (BitVec 32)} {A S : Nat} {K : BlockKind} (h : s.len.toNat = vs.size) :
    FTotalTriple (up (regionIn s.ptr A S K 4 (itemsBytes vs))) (Zig.readSlice (BitVec 32) 4 s)
      (fun r => ⟪r = vs⟫ ⋆ up (regionIn s.ptr A S K 4 (itemsBytes vs))) := by
  fsym

/-- An empty slice reads nothing, wherever its pointer is. -/
theorem read_empty {s : Slice} (h : s.len.toNat = 0) :
    FTotalTriple emp (Zig.readSlice (BitVec 32) 4 s) (fun r => ⟪r = #[]⟫) := by
  fsym

/-- A pointer into a block against the constant pointer of an empty slice, in a thread. -/
theorem ptrLe_const {p q : Ptr} {b : BlockId} {A : Nat} (hp : p.block = some b) (hq : q.block = none) (h0 : 0 ≤ q.off) :
    FTTotalTriple (known b A) (do let x ← Zig.ptrLe p q; let y ← Zig.ptrLe q p; pure (x, y))
      (fun r => ⟪r = (decide ((A : Int) + p.off ≤ q.off), decide (q.off ≤ (A : Int) + p.off))⟫ ⋆ known b A) := by
  fsym

-- The slice is longer than what the region holds: no rule reads it.
example {s : Slice} {vs : Array (BitVec 32)} {A S : Nat} {K : BlockKind} (_h : s.len.toNat = vs.size + 1) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn s.ptr A S K 4 (itemsBytes vs))) (Zig.readSlice (BitVec 32) 4 s)
        (fun r => ⟪r = vs⟫ ⋆ up (regionIn s.ptr A S K 4 (itemsBytes vs))) := by
      fsym
      done
  trivial

-- The result is the region's items, not others.
example {s : Slice} {vs ws : Array (BitVec 32)} {A S : Nat} {K : BlockKind} (_h : s.len.toNat = vs.size) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn s.ptr A S K 4 (itemsBytes vs))) (Zig.readSlice (BitVec 32) 4 s)
        (fun r => ⟪r = ws⟫ ⋆ up (regionIn s.ptr A S K 4 (itemsBytes vs))) := by
      fsym
      done
  trivial

end SepAuto.RegionRead
