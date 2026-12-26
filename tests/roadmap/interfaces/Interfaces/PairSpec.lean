import Interfaces.Pair
import Proofs.Lists.Grants
import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Typed
import ZigLean.Sep.Mem.Try

/-!
# A struct without padding, from `create` to `destroy`, for every allocator

`tests/roadmap/interfaces/pair.zig` allocates a `Pair` of two `u32` (`make`), uses its fields
(`swap`) and gives it back (`take`); `first` does all three. Every byte of a `Pair` is in a field.
A pair is its fields (`ptsFields`) and the rest of its grant (`FAllocInv.fieldsRest`), as the node
of `examples/lists` is, whose layout has padding (`Proofs/Lists/AllocNode.lean`): `make` gives both
(`push_of_grant`), `swap` needs the fields only, and `take` hands both to `destroy`
(`destroy_of_grant`), which needs the grant again. The rest keeps what the allocator's token names
of the block (`blockLabels`), and no byte.

The allocator is any that meets `CAllocSpec`; its entries are the environment's (`Ext`, premise
EXT-05). The statements name the struct and its fields; `pair_fits` is what its layout must meet.
They hold over the translations of Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1.
-/

namespace Interfaces.PairSpec

open Zig Zig.FAssn Interfaces.Pair

/-- The layout of `Pair`: its fields fit in a grant at alignment `2 ^ 2`. -/
theorem pair_fits : Enc.IsRecord.Fits Pair 2 := ⟨by decide, by decide⟩

/-- A pair of `x` and `y` that `I`'s allocator granted for the fee `φ`. -/
abbrev pair (I : FAllocInv) (φ : Frac) (x y : BitVec 32) (p : Ptr) : FAssn :=
  ptsFields p ({ a := x, b := y } : Pair) ⋆ I.fieldsRest Pair 2 φ p

/-- **`swap`** needs the fields and nothing of the grant. -/
theorem swap_spec (p : Ptr) (x y : BitVec 32) :
    FTotalTriple (ptsFields p ({ a := x, b := y } : Pair) ⋆ plain) (swap p)
      (fun _ => ptsFields p ({ a := y, b := x } : Pair) ⋆ plain) := by
  fsym

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`) and `Ext.call1` (`free`); `e`'s
other entries, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    free := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `make` -/

theorem create_spec (hfit : I.fits (8 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (mem_Allocator_create__anon_7265eff5088b ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 2 8 φ r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

-- the store of `a` at the start of the grant (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

/-- The grant as `make` wrote it. -/
theorem make_grant (x y : BitVec 32) (hfit : I.fits (8 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (make ⟨ctx, vtp⟩ x y)
      (fun r => I.own ⋆ (Lists.Alloc.pushedOr (I.grantedAs · 2 φ ({ a := x, b := y } : Pair)) I φ r ⋆
        vtR vtp fns.toList) ⋆ plain) := by
  fsym [create_spec ctx vtp fns I e φ hfit h]

seal make in
/-- **`make`** takes a fee and returns a pair of its arguments, or `error.OutOfMemory` and the fee
back. -/
theorem make_spec (x y : BitVec 32) (hfit : I.fits (8 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (make ⟨ctx, vtp⟩ x y)
      (fun r => I.own ⋆ (Lists.Alloc.pushedOr (pair I φ x y) I φ r ⋆
        vtR vtp fns.toList) ⋆ plain) :=
  Lists.Alloc.push_of_grant pair_fits (@make_grant _ ctx vtp fns I e φ x y hfit h)

/-! ## `take` -/

theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = 8)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 2 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_51b6f33ddba7 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_destroy__anon_51b6f33ddba7
  fsym [CAllocSpec.free' h]

/-- **The fields of a struct without padding and the rest of its grant go back** to the allocator. -/
theorem destroy_pair (p : Ptr) (x y : BitVec 32) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (pair I φ x y p ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_51b6f33ddba7 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) :=
  Lists.Alloc.destroy_of_grant pair_fits fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h

/-- **`take`** returns the field `b`, and the pair's fee is back. -/
theorem take_spec (p : Ptr) (x y : BitVec 32) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (pair I φ x y p ⋆ vtR vtp fns.toList) ⋆ plain) (take ⟨ctx, vtp⟩ p)
      (fun r => ⟪r = y⟫ ⋆ I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [destroy_pair ctx vtp fns I e φ (h := h)]

/-! ## `first` -/

/-- What `first` returns: its first argument, or `error.OutOfMemory`. -/
def firstOr (x : BitVec 32) : Except ErrName (BitVec 32) → Prop
  | .ok v => v = x
  | .error e => e = "OutOfMemory"

/-- **The whole life of a pair**: `first` returns its first argument or `error.OutOfMemory`, and the
fee is back in both cases, for every allocator that meets the contract. -/
theorem first_spec (x y : BitVec 32) (hfit : I.fits (8 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (first ⟨ctx, vtp⟩ x y)
      (fun r => ⟪firstOr x r⟫ ⋆ I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [make_spec ctx vtp fns I e φ (hfit := hfit) (h := h), swap_spec,
    take_spec ctx vtp fns I e φ (h := h)]

/-! ## Rejected

`fsym` does not prove `take` without the pair's own rest. That the fields of one grant and the rest
of another are no grant is a theorem: `tests/roadmap/sep-full/GrantLabelsCX.lean`
(`grants_apart`). -/

include vtp φ in
set_option linter.unusedVariables false in
/-- The rest of another pair's grant does not free this one. -/
example (p q : Ptr) (x y : BitVec 32) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) : True := by
  fail_if_success
    have : CTriple (I.own ⋆ ((ptsFields p ({ a := x, b := y } : Pair) ⋆ I.fieldsRest Pair 2 φ q) ⋆
        vtR vtp fns.toList) ⋆ plain) (take ⟨ctx, vtp⟩ p)
        (fun r => ⟪r = y⟫ ⋆ I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
      fsym [destroy_pair ctx vtp fns I e φ (h := h)]; done
  trivial

include vtp φ in
set_option linter.unusedVariables false in
/-- Nor do the fields alone. -/
example (p : Ptr) (x y : BitVec 32) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) : True := by
  fail_if_success
    have : CTriple (I.own ⋆ (ptsFields p ({ a := x, b := y } : Pair) ⋆ vtR vtp fns.toList) ⋆ plain)
        (take ⟨ctx, vtp⟩ p) (fun r => ⟪r = y⟫ ⋆ I.own ⋆ vtR vtp fns.toList ⋆ plain) := by
      fsym [destroy_pair ctx vtp fns I e φ (h := h)]; done
  trivial

end Interfaces.PairSpec
