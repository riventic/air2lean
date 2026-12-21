import Proofs.Lists.AppendCases

/-!
# The `append` loop (M03) for every golden Linux Open translation

`appendEach_spec` of each case's `ArrayListCode` instance (`Proofs/Lists/AppendCases.lean`): the
text between the `case instances` markers is generated from the public instance
(`Proofs/Lists/Policy.lean`) by `scripts/gen-integrity.py write-instances`.
-/

open Zig Zig.Full Zig.Full.FAssn Lists.ArrayList

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Append

open Lists.Open.V0_14_1.H_6c696e7578

variable [Ext]

-- BEGIN case instances
/-- Append each value with the translated `append`; an `OutOfMemory` is a reported result and
the loop goes on with the next value. -/
abbrev appendEach (p : Ptr) (a : mem_Allocator) (vs : List (BitVec 32)) :
    ConcM Tgt (List (Except ErrName Unit)) :=
  code.appendEach p a vs

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **The `append` loop** reports one result per value, each `ok` or `OutOfMemory`, and leaves
the list holding the original items followed by the values whose `append` succeeded, with the
fee back, for every allocator that meets the contract. `hfit`: the allocator's room for every
capacity the list can grow to on the way (`growTo`, as in `append_spec`). -/
theorem appendEach_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    ∀ (vs xs : List (BitVec 32)),
      (∀ n, xs.length ≤ n → n < xs.length + vs.length → I.fits (4 * growTo (n + 1)) 2) →
      CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
        (appendEach p ⟨ctx, vtp⟩ vs)
        (fun rs => ⟪ArrayListCode.Reported vs rs⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (alist I φ p (xs ++ ArrayListCode.succeeded vs rs) ⋆
            vtR vtp fns.toList)))) :=
  code.appendEach_spec ctx vtp fns I e φ p h
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Append

open Lists.Open.V0_15_2.H_6c696e7578

variable [Ext]

-- BEGIN case instances
/-- Append each value with the translated `append`; an `OutOfMemory` is a reported result and
the loop goes on with the next value. -/
abbrev appendEach (p : Ptr) (a : mem_Allocator) (vs : List (BitVec 32)) :
    ConcM Tgt (List (Except ErrName Unit)) :=
  code.appendEach p a vs

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **The `append` loop** reports one result per value, each `ok` or `OutOfMemory`, and leaves
the list holding the original items followed by the values whose `append` succeeded, with the
fee back, for every allocator that meets the contract. `hfit`: the allocator's room for every
capacity the list can grow to on the way (`growTo`, as in `append_spec`). -/
theorem appendEach_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    ∀ (vs xs : List (BitVec 32)),
      (∀ n, xs.length ≤ n → n < xs.length + vs.length → I.fits (4 * growTo (n + 1)) 2) →
      CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
        (appendEach p ⟨ctx, vtp⟩ vs)
        (fun rs => ⟪ArrayListCode.Reported vs rs⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (alist I φ p (xs ++ ArrayListCode.succeeded vs rs) ⋆
            vtR vtp fns.toList)))) :=
  code.appendEach_spec ctx vtp fns I e φ p h
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Append

open Lists.Open.V0_16_0.H_6c696e7578

variable [Ext]

-- BEGIN case instances
/-- Append each value with the translated `append`; an `OutOfMemory` is a reported result and
the loop goes on with the next value. -/
abbrev appendEach (p : Ptr) (a : mem_Allocator) (vs : List (BitVec 32)) :
    ConcM Tgt (List (Except ErrName Unit)) :=
  code.appendEach p a vs

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **The `append` loop** reports one result per value, each `ok` or `OutOfMemory`, and leaves
the list holding the original items followed by the values whose `append` succeeded, with the
fee back, for every allocator that meets the contract. `hfit`: the allocator's room for every
capacity the list can grow to on the way (`growTo`, as in `append_spec`). -/
theorem appendEach_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    ∀ (vs xs : List (BitVec 32)),
      (∀ n, xs.length ≤ n → n < xs.length + vs.length → I.fits (4 * growTo (n + 1)) 2) →
      CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
        (appendEach p ⟨ctx, vtp⟩ vs)
        (fun rs => ⟪ArrayListCode.Reported vs rs⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (alist I φ p (xs ++ ArrayListCode.succeeded vs rs) ⋆
            vtR vtp fns.toList)))) :=
  code.appendEach_spec ctx vtp fns I e φ p h
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Append

open Lists.Open.V0_17_1.H_6c696e7578

variable [Ext]

-- BEGIN case instances
/-- Append each value with the translated `append`; an `OutOfMemory` is a reported result and
the loop goes on with the next value. -/
abbrev appendEach (p : Ptr) (a : mem_Allocator) (vs : List (BitVec 32)) :
    ConcM Tgt (List (Except ErrName Unit)) :=
  code.appendEach p a vs

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **The `append` loop** reports one result per value, each `ok` or `OutOfMemory`, and leaves
the list holding the original items followed by the values whose `append` succeeded, with the
fee back, for every allocator that meets the contract. `hfit`: the allocator's room for every
capacity the list can grow to on the way (`growTo`, as in `append_spec`). -/
theorem appendEach_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    ∀ (vs xs : List (BitVec 32)),
      (∀ n, xs.length ≤ n → n < xs.length + vs.length → I.fits (4 * growTo (n + 1)) 2) →
      CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
        (appendEach p ⟨ctx, vtp⟩ vs)
        (fun rs => ⟪ArrayListCode.Reported vs rs⟫ ⋆
          (I.own ⋆ (I.fee φ ⋆ (alist I φ p (xs ++ ArrayListCode.succeeded vs rs) ⋆
            vtR vtp fns.toList)))) :=
  code.appendEach_spec ctx vtp fns I e φ p h
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Append
