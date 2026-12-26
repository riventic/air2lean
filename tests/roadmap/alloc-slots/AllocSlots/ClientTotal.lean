import AllocSlots.Client

/-!
# The client returns, over every allocator whose entries return

The statements of `Client.lean` with a deadline: from entries that return within `d` stops, std's `alloc` and
`free` return within `d`, `realloc` within `3 * d` (`remap`, or else `alloc` and `free`) and the client within
`5 * d`. In Zig 0.17.1 `alloc` and `realloc` keep their result in a stack slot, which a run can only be sure of
under a stack budget: the client owns the room for it (`cur t ⋆ sp t S D`), an upper bound for every version. The
proof text is that of `AllocBudget/ClientTotal.lean`, over this program's translation.
-/

namespace AllocSlots.Client

open Zig Zig.FAssn Gen AllocSlots

variable [Ext] {d : Nat} (ctx vtp : Ptr) (fs : VTableFns) (I : FAllocInv) (φ : Frac) (t S D : Nat)

/-- `free_undef`, and it returns. -/
theorem free_undef_total (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) (s : Slice)
    (ra : BitVec 64) (hs : 0 < s.len.toNat) :
    CTriple (I.own ⋆ I.granted s.ptr 0 φ (Array.replicate s.len.toNat .undef))
      (((CVTable.dispatch tables fs).free ctx s 0 ra).deadline d) (fun _ => I.own ⋆ I.fee φ) :=
  h.free' s 0 ra φ _ (by decide) (by simp) (by simpa using hs)

/-- `free_spec`, and it returns. -/
theorem free_total (s : Slice) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) :
    CTriple (I.own ⋆ (I.owned 0 φ s.ptr bs ⋆ vtR vtp fs.toList))
      ((mem_Allocator_free__anon_1e60e7ef40f5 ⟨ctx, vtp⟩ s).deadline d)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fs.toList)) := by
  fsym [free_undef_total ctx fs I φ h]

/-- `alloc_spec`, and it returns. -/
theorem alloc_total (n : BitVec 64) (hfit : I.fits n.toNat 0)
    (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆ (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫)))))
      ((mem_Allocator_alloc__anon_a8254a5f2b74 ⟨ctx, vtp⟩ n).deadline d)
      (fun r => I.own ⋆ (I.sliceResult 0 φ n n.toNat r ⋆ (vtR vtp fs.toList ⋆ (cur t ⋆ sp t S D)))) := by
  fsym [CAllocSpec.alloc h, Norm.mulWithOverflow_one]

/-- `realloc_spec`, and it returns: `remap`, or else `alloc` and `free`. -/
theorem realloc_total (s : Slice) (n : BitVec 64) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hfit : I.fits n.toNat 0) (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) :
    CTriple (I.own ⋆ (I.owned 0 φ s.ptr bs ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆
        (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫))))))
      ((mem_Allocator_realloc__anon_af0c43114565 ⟨ctx, vtp⟩ s n).deadline (3 * d))
      (fun r => I.own ⋆ (I.reallocResult 0 φ s.ptr bs n n.toNat r ⋆ (vtR vtp fs.toList ⋆
        (cur t ⋆ sp t S D)))) := by
  unfold mem_Allocator_realloc__anon_af0c43114565 mem_Allocator_reallocAdvanced__anon_0df1ef68623e
  fsym [CAllocSpec.alloc h, CAllocSpec.remap h, free_total ctx vtp fs I φ (h := h), free_undef_total ctx fs I φ h,
    Norm.mulWithOverflow_one]

/-- **The client over every allocator returns** (`client_spec`), within five calls of an entry. -/
theorem client_total (v : BitVec 8) (h4 : I.fits 4 0) (h8 : I.fits 8 0)
    (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆
        (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫))))))
      ((budget_budget_client ⟨ctx, vtp⟩ v).deadline (5 * d))
      (fun r => ⟪Out v r⟫ ⋆ (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆ (cur t ⋆ sp t S D)))))) := by
  fsym [fun t S D => alloc_total ctx vtp fs I φ t S D (h := h),
    fun t S D => realloc_total ctx vtp fs I φ t S D (h := h), free_total ctx vtp fs I φ (h := h)]

/-- **The client read in one thread is totally correct** at every depth that reaches the deadline. -/
theorem client_solo_total (v : BitVec 8) (h4 : I.fits 4 0) (h8 : I.fits 8 0)
    (h : CAllocSpec ((CVTable.dispatch tables fs).deadline d) ctx I) {n : Nat} (hn : 5 * d ≤ n) :
    FTotalTriple (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆
        (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫))))))
      (Sched.soloRun n (budget_budget_client ⟨ctx, vtp⟩ v))
      (fun r => ⟪Out v r⟫ ⋆ (I.own ⋆ (I.fee φ ⋆ (I.fee φ ⋆ (vtR vtp fs.toList ⋆ (cur t ⋆ sp t S D)))))) :=
  (client_total ctx vtp fs I φ t S D v h4 h8 h).deadline_solo hn

end AllocSlots.Client
