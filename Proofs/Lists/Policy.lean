import Proofs.Lists.Append

/-!
# An `append` loop for every allocator (M03), public translation

`appendEach` calls the translated `ArrayListUnmanaged(u32).append` of the open translation
(`Proofs/Lists/Open.lean`) once per value and keeps going after `error.OutOfMemory`, as a caller
that reports each failure would. `appendEach_spec` is `ArrayListCode.appendEach_spec`
(`Proofs/Lists/AppendCode.lean`, stated and proved once for every translation) of the public
instance `Lists.Append.code`: it holds for every allocator that meets the allocator contract
`CAllocSpec`, so for every failure decision the allocator makes. The golden Linux Open cases
(`Proofs/Lists/PolicyCases.lean`) are generated from the text between the `case instances`
markers (`scripts/gen-integrity.py write-instances`).

Like `append_spec` this is a `CTriple` (partial correctness, no panic): the allocator contract
is one, so a client of an arbitrary allocator gets no more.
-/

namespace Lists.Append

open Zig Zig.Full Zig.Full.FAssn Lists.Open Lists.Alloc Lists.ArrayList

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

end Lists.Append
