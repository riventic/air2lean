import AllocBudget.Gen
import ZigLean.Sep.Inv.Tally
import ZigLean.Sep.Iface.AllocHolding
import ZigLean.Sep.Alloc.AllocBridge

/-!
# The program's own allocator: its entries, the module's allocators and its invariant

`Budget` (`budget.zig`) passes every request on to a child allocator and keeps the bytes that are out within
`limit`. `vt` is its four translated entries and `tables` the module's candidates for a call through a
`std.mem.Allocator.VTable`: `Budget`'s entries, the translated `FixedBufferAllocator`'s and, for any other
pointer, the environment's (`Ext`, `docs/interfaces.md`). So a child is any allocator of the program, another
`Budget` included, or one from outside.

The invariant is the library's counting family (`ZigLean/Sep/Inv/Tally.lean`) at the struct's memory `mem`. The
state also holds the plain mode (`FAllocInv.holding`): an entry that may call itself through the child's vtable
counts a step of the clock.
-/

namespace AllocBudget

open Zig Zig.FAssn Gen

/-- The alignment argument of the entries, from its log2. -/
abbrev al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

section

variable [Ext]

/-- `Budget`'s four entries. -/
def vt : CVTable Tgt where
  alloc c n k ra := Budget_alloc c n (al k) ra
  resize c s k n ra := Budget_resize c s (al k) n ra
  remap c s k n ra := Budget_remap c s (al k) n ra
  free c s k ra := Budget_free c s (al k) ra

/-- The translated `FixedBufferAllocator`'s four entries. -/
def fbaVt : RawVTable where
  alloc c n k ra := heap_FixedBufferAllocator_alloc c n (al k) ra
  resize c s k n ra := heap_FixedBufferAllocator_resize c s (al k) n ra
  remap c s k n ra := heap_FixedBufferAllocator_remap c s (al k) n ra
  free c s k ra := heap_FixedBufferAllocator_free c s (al k) ra

/-- The environment's entries. -/
def env : AllocEnv Tgt where
  alloc f a := Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
  resize f a := Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  remap f a := Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
  free f a := Ext.call3 f a.1 a.2.1 (al a.2.2.1) a.2.2.2

/-- **The allocators that a call through a vtable reaches** in this module: `Budget`'s functions, the
`FixedBufferAllocator`'s, and the environment's. -/
def tables : AllocTables Tgt where
  alloc := [(⟨some 0, 0⟩, fun a => Budget_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 5, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
  resize := [(⟨some 1, 0⟩, fun a => Budget_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 6, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  remap := [(⟨some 2, 0⟩, fun a => Budget_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 7, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  free := [(⟨some 3, 0⟩, fun a => Budget_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 8, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
  env := env

end

/-- The function pointers in `Budget`'s vtable. -/
abbrev fns : VTableFns := ⟨⟨some 0, 0⟩, ⟨some 1, 0⟩, ⟨some 2, 0⟩, ⟨some 3, 0⟩⟩

/-- The function pointers in the `FixedBufferAllocator`'s vtable. -/
abbrev fbaFns : VTableFns := ⟨⟨some 5, 0⟩, ⟨some 6, 0⟩, ⟨some 7, 0⟩, ⟨some 8, 0⟩⟩

/-- A call through `Budget`'s vtable runs its entries. -/
theorem selects [Ext] : Selects tables fns vt := ⟨rfl, rfl, rfl, rfl⟩

/-- A call through the `FixedBufferAllocator`'s vtable runs its entries. -/
theorem fbaSelects [Ext] : Selects tables fbaFns (CVTable.ofRaw fbaVt) := ⟨rfl, rfl, rfl, rfl⟩

/-- The memory of the `Budget` at `ctx` over the child `CI` with the limit `L` when `used` is `u`. -/
def mem (CI : ChildAlloc) (ctx : Ptr) (L u : BitVec 64) : FAssn :=
  (FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind => up (regionIn ctx A S K 8 CI.bytes)) ⋆
    (up (pts (ctx.add 16) 8 L) ⋆ up (pts (ctx.add 24) 8 u))

/-- The invariant of the `Budget` at `ctx` over the child `CI` with the limit `L` when `used` is a number that
`P` says; `γ` names its count. -/
abbrev invAt (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (γ : Nat) (P : Nat → Prop) : FAllocInv :=
  tallyInvAt (mem CI ctx L) L.toNat CI γ P

/-- The invariant of the `Budget`: any count within the limit. -/
abbrev inv (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (γ : Nat) : FAllocInv :=
  tallyInv (mem CI ctx L) L.toNat CI γ

/-- The invariant as an instance of the contract: the state also holds the plain mode. -/
abbrev specInv (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (γ : Nat) : FAllocInv := (inv CI ctx L γ).holding plain

/-- The child allocator read back from its bytes in the struct. -/
theorem child_decode (CI : ChildAlloc) : Enc.decode CI.bytes = pure (⟨CI.cctx, CI.vtp⟩ : mem_Allocator) := by
  simp only [Enc.decode, Enc.Parts.decode, ChildAlloc.decodeAt0, ChildAlloc.decodeAt8]; rfl

end AllocBudget
