import AllocSlots.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# A client of any allocator

`client` is the client of `alloc-budget` (`budget.zig`, compiled into this program too): it takes a
`std.mem.Allocator` and names none. `client_spec` holds for every allocator that the module's calls reach and that
meets the contract: `Pool`, or the environment's. Its code is walked through std's translated wrappers (`alloc`,
`realloc`, `free`), with the contract's rules at the calls through the vtable. The proof text is that of
`AllocBudget/Client.lean`, over this program's translation.
-/

namespace AllocSlots.Client

open Zig Zig.FAssn Gen AllocSlots

/-- What the client computes from `v`: two bytes `v` and the byte `v +% 1`. -/
def expected (v : BitVec 8) : BitVec 32 := BitVec.ofNat 32 (v.toNat + v.toNat + (v + 1).toNat)

/-- The client's result: its sum, or out of memory. -/
def Out (v : BitVec 8) : Except ErrName (BitVec 32) → Prop
  | .ok r => r = expected v
  | .error e => e = "OutOfMemory"

section

variable [Ext] (ctx vtp : Ptr) (fs : VTableFns) (I : FAllocInv) (φ : Frac)

/-- The contract's `free` for the bytes that std's wrappers release: they set them to undefined first. -/
theorem free_undef (h : CAllocSpec (CVTable.dispatch tables fs) ctx I) (s : Slice) (ra : BitVec 64)
    (hs : 0 < s.len.toNat) :
    CTriple (I.own ⋆ I.granted s.ptr 0 φ (Array.replicate s.len.toNat .undef))
      ((CVTable.dispatch tables fs).free ctx s 0 ra) (fun _ => I.own ⋆ I.fee φ) :=
  h.free' s 0 ra φ _ (by decide) (by simp) (by simpa using hs)

/-- `a.free(s)`: the grant goes back for its fee. -/
theorem free_spec (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (h : CAllocSpec (CVTable.dispatch tables fs) ctx I) :
    CTriple (I.own ⋆ (I.owned 0 φ s.ptr bs ⋆ vtR vtp fs.toList))
      (mem_Allocator_free__anon_1e60e7ef40f5 ⟨ctx, vtp⟩ s)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fs.toList)) := by
  fsym [free_undef ctx fs I φ h]

/-- `a.alloc(u8, n)`: `n` undefined bytes, or `error.OutOfMemory` and the fee back. -/
theorem alloc_spec (n : BitVec 64) (hfit : I.fits n.toNat 0) (h : CAllocSpec (CVTable.dispatch tables fs) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fs.toList) ⋆ plain)
      (mem_Allocator_alloc__anon_a8254a5f2b74 ⟨ctx, vtp⟩ n)
      (fun r => I.own ⋆ (I.sliceResult 0 φ n n.toNat r ⋆ vtR vtp fs.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- `a.realloc(s, n)`: in place or moved, with the common prefix; or `error.OutOfMemory` and the old grant. -/
theorem realloc_spec (s : Slice) (n : BitVec 64) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hfit : I.fits n.toNat 0) (h : CAllocSpec (CVTable.dispatch tables fs) ctx I) :
    CTriple (I.own ⋆ (I.owned 0 φ s.ptr bs ⋆ (I.fee φ ⋆ vtR vtp fs.toList)) ⋆ plain)
      (mem_Allocator_realloc__anon_af0c43114565 ⟨ctx, vtp⟩ s n)
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ vtR vtp fs.toList) ⋆ plain) := by
  unfold mem_Allocator_realloc__anon_af0c43114565 mem_Allocator_reallocAdvanced__anon_0df1ef68623e
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, free_spec ctx vtp fs I φ (h := h), free_undef ctx fs I φ h,
    Norm.mulWithOverflow_one]

/-- **The client over every allocator**: it returns its sum, or `error.OutOfMemory`, and the allocator's state and
both fees come back on every path: nothing is leaked. -/
theorem client_spec (v : BitVec 8) (h4 : I.fits 4 0) (h8 : I.fits 8 0)
    (h : CAllocSpec (CVTable.dispatch tables fs) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ vtR vtp fs.toList)) ⋆ plain) (budget_budget_client ⟨ctx, vtp⟩ v)
      (fun r => ⟪Out v r⟫ ⋆
        (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ vtR vtp fs.toList)) ⋆ plain)) := by
  fsym [alloc_spec ctx vtp fs I φ (h := h), realloc_spec ctx vtp fs I φ (h := h), free_spec ctx vtp fs I φ (h := h)]

end

end AllocSlots.Client
