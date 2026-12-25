import AllocWrappers.Inv
import ZigLean.Sep.Iface.AllocHolding

/-!
# The wrappers' entries and the module's allocators

`wrappers.zig` defines four allocators over a child. `quotaVt`, `counterVt` and `forwardVt` are the translated
entries of the three that the generated family covers, and `tables` the module's candidates for a call through a
`std.mem.Allocator.VTable`, `Peak`'s and the `FixedBufferAllocator`'s among them, with the environment's (`Ext`,
`docs/interfaces.md`) for any other pointer. The invariants are generated (`Inv.lean`).
-/

namespace AllocWrappers

open Zig Zig.FAssn Gen

/-- The alignment argument of the entries, from its log2. -/
abbrev al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

section

variable [Ext]

/-- `Quota`'s four entries. -/
def quotaVt : CVTable Tgt where
  alloc c n k ra := Quota_take c n (al k) ra
  resize c s k n ra := Quota_grow c s (al k) n ra
  remap c s k n ra := Quota_move c s (al k) n ra
  free c s k ra := Quota_give c s (al k) ra

/-- `Counter`'s four entries; std's `noRemap` is its `remap`. -/
def counterVt : CVTable Tgt where
  alloc c n k ra := Counter_alloc c n (al k) ra
  resize c s k n ra := Counter_resize c s (al k) n ra
  remap c s k n ra := ConcM.liftMem (mem_Allocator_noRemap c s (al k) n ra)
  free c s k ra := Counter_free c s (al k) ra

/-- `Forward`'s four entries. -/
def forwardVt : CVTable Tgt where
  alloc c n k ra := Forward_alloc c n (al k) ra
  resize c s k n ra := Forward_resize c s (al k) n ra
  remap c s k n ra := Forward_remap c s (al k) n ra
  free c s k ra := Forward_free c s (al k) ra

/-- The environment's entries. -/
def env : AllocEnv Tgt where
  alloc f a := Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
  resize f a := Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  remap f a := Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  free f a := Ext.call3 f a.1 a.2.1 (al a.2.2.1) a.2.2.2

/-- **The allocators that a call through a vtable reaches** in this module. -/
def tables : AllocTables Tgt where
  alloc := [(⟨some 0, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2)),
    (⟨some 4, 0⟩, fun a => Counter_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 8, 0⟩, fun a => Forward_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 12, 0⟩, fun a => Peak_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 15, 0⟩, fun a => Quota_take a.1 a.2.1 (al a.2.2.1) a.2.2.2)]
  resize := [(⟨some 1, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 5, 0⟩, fun a => Counter_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 9, 0⟩, fun a => Forward_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 13, 0⟩, fun a => ConcM.liftMem (mem_Allocator_noResize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 16, 0⟩, fun a => Quota_grow a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)]
  remap := [(⟨some 2, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 6, 0⟩, fun a => ConcM.liftMem (mem_Allocator_noRemap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 10, 0⟩, fun a => Forward_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 17, 0⟩, fun a => Quota_move a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)]
  free := [(⟨some 3, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2)),
    (⟨some 7, 0⟩, fun a => Counter_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 11, 0⟩, fun a => Forward_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 14, 0⟩, fun a => Peak_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 18, 0⟩, fun a => Quota_give a.1 a.2.1 (al a.2.2.1) a.2.2.2)]
  env := env

end

/-- The function pointers in `Quota`'s vtable (global 24). -/
abbrev quotaFns : VTableFns := ⟨⟨some 15, 0⟩, ⟨some 16, 0⟩, ⟨some 17, 0⟩, ⟨some 18, 0⟩⟩

/-- The function pointers in `Counter`'s vtable (global 21). -/
abbrev counterFns : VTableFns := ⟨⟨some 4, 0⟩, ⟨some 5, 0⟩, ⟨some 6, 0⟩, ⟨some 7, 0⟩⟩

/-- The function pointers in `Forward`'s vtable (global 22). -/
abbrev forwardFns : VTableFns := ⟨⟨some 8, 0⟩, ⟨some 9, 0⟩, ⟨some 10, 0⟩, ⟨some 11, 0⟩⟩

/-- A call through each vtable runs the wrapper's entries. -/
theorem quotaSelects [Ext] : Selects tables quotaFns quotaVt := ⟨rfl, rfl, rfl, rfl⟩
theorem counterSelects [Ext] : Selects tables counterFns counterVt := ⟨rfl, rfl, rfl, rfl⟩
theorem forwardSelects [Ext] : Selects tables forwardFns forwardVt := ⟨rfl, rfl, rfl, rfl⟩

end AllocWrappers
