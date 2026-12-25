import ArenaSpecFixed.Retain
import ZigLean.Sep.Mem.RegionRead

/-!
# The `std.mem.Allocator` wrappers that the session calls, for every allocator

`create`, `dupe` and `destroy` of `session.zig` (`AllocArena/ArenaFixedLinux.lean`), over the allocator that a vtable selects
among the module's (`ArenaSpecFixed.tables`), from its contract `CAllocSpec` alone: any invariant
`I`, any fee `φ`.
-/

namespace Session

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac)
  (h : CAllocSpec (CVTable.dispatch tables fns) ctx I)

include h in
/-- `a.create(Copy)`: 24 undefined bytes at alignment 8, or `error.OutOfMemory` and the fee back. -/
theorem create_spec (hfit : I.fits (24 : BitVec 64).toNat 3) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList))
      (mem_Allocator_create__anon_1e39676912c1 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 3 24 φ r ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.alloc h]

theorem mulWithOverflow_one (x : BitVec 64) :
    Zig.mulWithOverflow false (1#64) x = (x, 0#1) := by
  simp [Zig.mulWithOverflow, BitVec.umulOverflow, x.isLt]

/-- An empty `a.alloc(u8, 0)` calls no allocator: the constant pointer. -/
theorem alloc_empty (P : FAssn) (n : BitVec 64) (hn : n.toNat = 0) :
    CTriple P (mem_Allocator_alloc__anon_a8254a5f2b74 ⟨ctx, vtp⟩ n)
      (fun r => ⟪r = .ok ⟨⟨none, 18446744073709551615⟩, n⟩⟫ ⋆ P) := by
  fsym [mulWithOverflow_one]

include h in
/-- `a.alloc(u8, n)` of `n ≠ 0` bytes: a grant of undefined bytes, or `error.OutOfMemory` and the
fee back. -/
theorem alloc_spec (n : BitVec 64) (hpos : 0 < n.toNat) (hfit : I.fits n.toNat 0) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList))
      (mem_Allocator_alloc__anon_a8254a5f2b74 ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (I.sliceResult 0 φ n n.toNat r ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.alloc h, mulWithOverflow_one]

/-- `a.dupe(u8, s)` of an empty slice: no allocator is called. -/
theorem dupe_empty (s : Slice) {b : BlockId} {B : Nat} (hb : s.ptr.block = some b)
    (hn : s.len.toNat = 0) :
    CTriple (known b B) (mem_Allocator_dupe__anon_63991a21d32c ⟨ctx, vtp⟩ s)
      (fun r => ⟪r = .ok ⟨⟨none, 18446744073709551615⟩, s.len⟩⟫ ⋆ known b B) := by
  unfold mem_Allocator_dupe__anon_63991a21d32c
  fsym [alloc_empty]

include h in
/-- `a.dupe(u8, s)` of a nonempty slice of the bytes `vs`: a grant of a copy, or
`error.OutOfMemory` and the fee back; the source stays. -/
theorem dupe_spec (s : Slice) {A Sz : Nat} {K : BlockKind} {a : Nat} (vs : Array (BitVec 8))
    (hlen : s.len.toNat = vs.size) (hpos : 0 < vs.size) (hfit : I.fits vs.size 0) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (up (regionIn s.ptr A Sz K a (itemsBytes vs)) ⋆ vtR vtp fns.toList)))
      (mem_Allocator_dupe__anon_63991a21d32c ⟨ctx, vtp⟩ s)
      (fun r => I.own ⋆ (I.bytesResult 0 φ s.len (itemsBytes vs) r ⋆
        (up (regionIn s.ptr A Sz K a (itemsBytes vs)) ⋆ vtR vtp fns.toList))) := by
  have hz : (itemsBytes vs).size = vs.size := by rw [itemsBytes_size]; exact Nat.mul_one _
  rw [← hlen] at hfit
  unfold mem_Allocator_dupe__anon_63991a21d32c
  fsym [alloc_spec ctx vtp fns I φ h]

include h in
/-- `a.create(u64)`: 8 undefined bytes at alignment 8, or `error.OutOfMemory` and the fee back. -/
theorem createWord_spec (hfit : I.fits (8 : BitVec 64).toNat 3) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList))
      (mem_Allocator_create__anon_496c6df2f4ba ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 3 8 φ r ⋆ vtR vtp fns.toList)) := by
  fsym [CAllocSpec.alloc h]

include h in
/-- `a.destroy(p)` of a `*u64`: the grant goes back, with its fee. -/
theorem destroyWord_spec (p : Ptr) (bs : Array Byte) (hbs : bs.size = 8) :
    CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_d74a2d8a982d ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (I.freed p ⋆ vtR vtp fns.toList))) := by
  unfold mem_Allocator_destroy__anon_d74a2d8a982d
  fsym [CAllocSpec.free h]

end Session
