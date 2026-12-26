import AllocSlots.Inv
import ZigLean.Sep.Alloc.AllocBridge

/-!
# The program's slot pool: its entries and the module's allocators

`Pool` (`slots.zig`) is an allocator with no child: it hands out the slots of a slice that it was given. `vt` is its
four translated entries and `tables` the module's candidates for a call through a `std.mem.Allocator.VTable`:
`Pool`'s entries and, for any other pointer, the environment's (`Ext`, `docs/interfaces.md`).

The invariant is generated (`Inv.lean`): the struct's memory `Pool.mem` and over it the library's slot-pool family
(`ZigLean/Sep/Inv/SlotPool.lean`), `Pool.invAt` in the states that a predicate says and `Pool.inv` in any state.
-/

namespace AllocSlots

open Zig Zig.FAssn Gen

/-- The alignment argument of the entries, from its log2. -/
abbrev al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

/-- `Pool`'s four entries. -/
def vt : RawVTable where
  alloc c n k ra := Pool_alloc c n (al k) ra
  resize c s k n ra := Pool_resize c s (al k) n ra
  remap c s k n ra := Pool_remap c s (al k) n ra
  free c s k ra := Pool_free c s (al k) ra

section

variable [Ext]

/-- The environment's entries. No function of the module calls a `resize` through a vtable. -/
def env : AllocEnv Tgt where
  alloc f a := Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
  resize _ _ := throw .illegal
  remap f a := Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  free f a := Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2

/-- **The allocators that a call through a vtable reaches** in this module: `Pool`'s functions and the
environment's. -/
def tables : AllocTables Tgt where
  alloc := [(⟨some 1, 0⟩, fun a => ConcM.liftMem (Pool_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
  resize := [(⟨some 2, 0⟩, fun a => ConcM.liftMem (Pool_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  remap := [(⟨some 3, 0⟩, fun a => ConcM.liftMem (Pool_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  free := [(⟨some 4, 0⟩, fun a => ConcM.liftMem (Pool_free a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
  env := env

end

/-- The function pointers in `Pool`'s vtable. -/
abbrev fns : VTableFns := ⟨⟨some 1, 0⟩, ⟨some 2, 0⟩, ⟨some 3, 0⟩, ⟨some 4, 0⟩⟩

/-- A call through `Pool`'s vtable runs its entries. -/
theorem selects [Ext] : Selects tables fns (CVTable.ofRaw vt) := ⟨rfl, rfl, rfl, rfl⟩

end AllocSlots
