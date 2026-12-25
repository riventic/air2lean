import AllocSlots.Gen
import ZigLean.Sep.Inv.SlotPool
import ZigLean.Sep.Alloc.AllocBridge

/-!
# The program's slot pool: its entries, the module's allocators and the pool's memory

`Pool` (`slots.zig`) is an allocator with no child: it hands out the slots of a slice that it was given. `vt` is its
four translated entries and `tables` the module's candidates for a call through a `std.mem.Allocator.VTable`:
`Pool`'s entries and, for any other pointer, the environment's (`Ext`, `docs/interfaces.md`).

The invariant is the library's slot-pool family (`ZigLean/Sep/Inv/SlotPool.lean`) over the struct's memory `mem`:
slots of 16 bytes at the alignment `2 ^ 3`.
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

/-- The memory of the `Pool` at `ctx` over the `n` slots of the region `N` when `c` slots are cut and `hd` is the first
free one. -/
def mem (ctx : Ptr) (N : BumpBuf) (n : BitVec 64) (c : Nat) (hd : Option Ptr) : FAssn :=
  FAssn.ex fun w : BitVec 64 => ⟪w.toNat = c ∧ N.cap = 16 * n.toNat⟫ ⋆ (alignedAt ctx 8 ⋆
    (up (pts ctx 8 (⟨N.ptr, n⟩ : Slice)) ⋆ (up (pts (ctx.add 16) 8 w) ⋆ up (pts (ctx.add 24) 8 hd))))

/-- The invariant of the `Pool` in the states that `P` says: the number of slots that were cut and the free ones. -/
abbrev invAt (ctx : Ptr) (N : BumpBuf) (n : BitVec 64) (P : Nat → List Ptr → Prop) : FAllocInv :=
  slotInvAt (mem ctx N n) N 16 3 P

/-- The invariant of the `Pool`, in any state. -/
abbrev inv (ctx : Ptr) (N : BumpBuf) (n : BitVec 64) : FAllocInv := slotInv (mem ctx N n) N 16 3

end AllocSlots
