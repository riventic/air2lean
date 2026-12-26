import AllocPools.Inv
import ZigLean.Sep.Alloc.AllocBridge

/-!
# The entries of the two slot pools

`pools.zig` defines six allocators over their own slots. `cellsVt` and `linesVt` are the translated entries of the two
that the generated family covers. The invariants are generated (`Inv.lean`).
-/

namespace AllocPools

open Zig Gen

/-- The alignment argument of the entries, from its log2. -/
abbrev al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

/-- `Cells`' four entries; std's `noResize` and `noRemap` are two of them. -/
def cellsVt : RawVTable where
  alloc c n k ra := Cells_take c n (al k) ra
  resize c s k n ra := mem_Allocator_noResize c s (al k) n ra
  remap c s k n ra := mem_Allocator_noRemap c s (al k) n ra
  free c s k ra := Cells_give c s (al k) ra

/-- `Lines`' four entries, two of them std's again. -/
def linesVt : RawVTable where
  alloc c n k ra := Lines_alloc c n (al k) ra
  resize c s k n ra := mem_Allocator_noResize c s (al k) n ra
  remap c s k n ra := mem_Allocator_noRemap c s (al k) n ra
  free c s k ra := Lines_free c s (al k) ra

end AllocPools
