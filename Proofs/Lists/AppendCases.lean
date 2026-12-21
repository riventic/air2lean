import Proofs.Lists.AppendCode
import Proofs.Lists.GrowthCases

/-!
# `ArrayListUnmanaged(u32).append` for every golden Linux Open translation

Each case instantiates `ArrayListCode` (`Proofs/Lists/AppendCode.lean`) with its own generated
module (`Proofs/Lists/Open/V…/H_…/Gen.lean`): the environment's allocator entries of its `Ext`
(`extEnv`), its growth code (`Proofs/Lists/GrowthCases.lean`, exact on a full list: from the
capacity on Zig 0.14.1 and 0.15.2, from the new length on 0.16.0 and 0.17.1) with the rule for its call, and
the instance text between the `case instances` markers, which `scripts/gen-integrity.py
write-instances` generates from the public instance (`Proofs/Lists/Append.lean`): `fsym` walks
each case's own code. The case theorems `append_cap_spec`, `append_bounded` and `append_spec` are
the structure's theorems of the case's instance.

Zig 0.14.1's std names the list `ArrayListAlignedUnmanaged`; the generator renames the public
text's names for it (`STD_NAMES`).
-/

open Zig Zig.Full Zig.Full.FAssn Lists.ArrayList
open Lists.Append (Growth)

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Append

open Lists.Open.V0_14_1.H_6c696e7578

/-- The translation's growth request (from the capacity), exact on a full list. -/
abbrev growthCode : Growth.Code := Growth.linux0141

/-- `growCapacity(current, minimum)` of a full list (`Growth.Code.step`). -/
theorem growStep {P : FAssn} (c n : BitVec 64) (h : n.toNat = c.toNat + 1) :
    FTotalTriple P (StateT.lift (array_list_ArrayListAlignedUnmanaged_u32_null_growCapacity c n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = growthCode.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P) :=
  growthCode.step c n h

variable [Ext]

/-- The environment's allocator entries of this translation's `Ext`. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  extEnv (fun k => (⟨BitVec.ofNat 6 k⟩ : mem_Alignment)) Ext.call0 Ext.call1 Ext.call2 e

-- BEGIN case instances
/-- The header with the items pointer, length and capacity. The interface checks prove the exact
constructor equation for every supported `Append` translation, including the unlocked
`pointer_stability` on 0.17.1. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_ArrayListAlignedUnmanaged_u32_null := by
  constructor
  · exact ⟨ptr, len⟩
  · exact cap
  all_goals exact ⟨.unlocked⟩

theorem remap_spec : RemapContract env mem_Allocator.mk mem_Allocator_remap__anon_fdce5ddbfdcf := by
  intro ctx vtp fns I e φ s n bs hlen hs h0 hn hfit h
  unfold mem_Allocator_remap__anon_fdce5ddbfdcf
  fsym [CAllocSpec.remap h]

theorem alignedAlloc_spec :
    AlignedAllocContract env mem_Allocator.mk mem_Allocator_alignedAlloc__anon_867b1b77a8ed := by
  intro ctx vtp fns I e φ n hfit h
  fsym [CAllocSpec.alloc h]

theorem free_spec : FreeContract env mem_Allocator.mk mem_Allocator_free__anon_10fd68fdc68d := by
  intro ctx vtp fns I e φ s bs hlen hs h0 h
  unfold mem_Allocator_free__anon_10fd68fdc68d
  -- the freed bytes: `@memset` to `undefined` of the bytes of the items (`sliceAsBytes` before 0.16.0)
  fsym [fun (s : Slice) ra (bs : Array Byte) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) =>
    CAllocSpec.free' h s 2 ra φ bs (by decide) h2 h3]

theorem precise_pos :
    PrecisePos env mem_Allocator.mk hdrVal array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs bs hbs hc4 hcap hxs hit hle hg hfit h
  unfold array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacityPrecise
  fsym [remap_spec ctx vtp fns I e φ (_h := h), alignedAlloc_spec ctx vtp fns I e φ (_h := h),
    free_spec ctx vtp fns I e φ (_h := h)]
  all_goals first
    | exact ItemsOk.keep hit ‹keepsPrefix _ _› (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.copy hit (by fsym_arith) (by fsym_arith) (by fsym_arith)

theorem precise_zero :
    PreciseZero env mem_Allocator.mk hdrVal array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs hcap hxs hle hg hfit h
  unfold array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacityPrecise
  fsym [alignedAlloc_spec ctx vtp fns I e φ (_h := h)]
  all_goals exact ItemsOk.of_length (by fsym_arith)

attribute [local fsym_arith] List.length_append List.length_singleton List.length_cons List.length_nil

theorem append_pos_cap :
    AppendPos env mem_Allocator.mk hdrVal growthCode.growTo array_list_ArrayListAlignedUnmanaged_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_ArrayListAlignedUnmanaged_u32_null_append array_list_ArrayListAlignedUnmanaged_u32_null_addOne
    array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacity
  fsym [precise_pos ctx vtp fns I e φ (_h := h), growStep]
  all_goals (apply ItemsOk.push v <;> first | assumption | fsym_arith)

-- the store of `v` at item `0` of a new buffer (not a default rule, `Full/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0 in
theorem append_zero_cap :
    AppendZero env mem_Allocator.mk hdrVal growthCode.growTo array_list_ArrayListAlignedUnmanaged_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_ArrayListAlignedUnmanaged_u32_null_append array_list_ArrayListAlignedUnmanaged_u32_null_addOne
    array_list_ArrayListAlignedUnmanaged_u32_null_ensureTotalCapacity
  fsym [precise_zero ctx vtp fns I e φ (_h := h), growStep]
  all_goals first
    | exact ItemsOk.push v (ItemsOk.of_length (by fsym_arith)) (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.of_length (by fsym_arith)

/-- `std.ArrayListUnmanaged(u32)` of this translation. -/
def code : ArrayListCode Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := env
  H := array_list_ArrayListAlignedUnmanaged_u32_null
  hdr := hdrVal
  growth := growthCode.toGrowth
  append := array_list_ArrayListAlignedUnmanaged_u32_null_append
  pos := append_pos_cap
  zero := append_zero_cap

omit [Ext] in
/-- The capacity formula checked against the translated call in `GrowthCases`. -/
abbrev growth : Growth := growthCode.toGrowth

omit [Ext] in
abbrev growTo (n : Nat) : Nat := growth.growTo n

omit [Ext] in
/-- The list at `p` holds `xs`. -/
def alist (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alist hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alist I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist I φ p xs

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  Hdr.alistCap hdrVal I φ p xs c

omit [Ext] in
/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains. -/
abbrev appendedCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (c : Nat) : Except ErrName Unit → FAssn :=
  Hdr.appendedCap hdrVal I φ growTo p xs v c

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items. -/
abbrev alistBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alistBounded hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives to a list within the bound. -/
abbrev appendedBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32))
    (v : BitVec 32) : Except ErrName Unit → FAssn :=
  Hdr.appendedBounded hdrVal I φ p xs v

omit [Ext] in
theorem appended_eq (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    ∀ x, appended I φ p xs v x = Hdr.appended hdrVal I φ p xs v x
  | .ok _ => rfl
  | .error _ => rfl

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **`append` with the capacity it retains** (P06), `ArrayListCode.append_cap_spec`. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList)))
      (array_list_ArrayListAlignedUnmanaged_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v c r ⋆ vtR vtp fns.toList))) :=
  code.append_cap_spec ctx vtp fns I e φ p xs v c hfit h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation), `ArrayListCode.append_spec`. -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_ArrayListAlignedUnmanaged_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (code.append_spec ctx vtp fns I e φ p xs v hfit h).post fun r _ h => by
    rwa [appended_eq]

/-- **Every `append` keeps the retained capacity within the bound** (P06),
`ArrayListCode.append_bounded`. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistBounded I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_ArrayListAlignedUnmanaged_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedBounded I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  code.append_bounded ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Append

open Lists.Open.V0_15_2.H_6c696e7578

/-- The translation's growth request (from the capacity), exact on a full list. -/
abbrev growthCode : Growth.Code := Growth.linux0152

/-- `growCapacity(current, minimum)` of a full list (`Growth.Code.step`). -/
theorem growStep {P : FAssn} (c n : BitVec 64) (h : n.toNat = c.toNat + 1) :
    FTotalTriple P (StateT.lift (array_list_Aligned_u32_null_growCapacity c n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = growthCode.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P) :=
  growthCode.step c n h

variable [Ext]

/-- The environment's allocator entries of this translation's `Ext`. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  extEnv (fun k => (⟨BitVec.ofNat 6 k⟩ : mem_Alignment)) Ext.call0 Ext.call1 Ext.call2 e

-- BEGIN case instances
/-- The header with the items pointer, length and capacity. The interface checks prove the exact
constructor equation for every supported `Append` translation, including the unlocked
`pointer_stability` on 0.17.1. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_Aligned_u32_null := by
  constructor
  · exact ⟨ptr, len⟩
  · exact cap
  all_goals exact ⟨.unlocked⟩

theorem remap_spec : RemapContract env mem_Allocator.mk mem_Allocator_remap__anon_fdce5ddbfdcf := by
  intro ctx vtp fns I e φ s n bs hlen hs h0 hn hfit h
  unfold mem_Allocator_remap__anon_fdce5ddbfdcf
  fsym [CAllocSpec.remap h]

theorem alignedAlloc_spec :
    AlignedAllocContract env mem_Allocator.mk mem_Allocator_alignedAlloc__anon_0b20c0554625 := by
  intro ctx vtp fns I e φ n hfit h
  fsym [CAllocSpec.alloc h]

theorem free_spec : FreeContract env mem_Allocator.mk mem_Allocator_free__anon_10fd68fdc68d := by
  intro ctx vtp fns I e φ s bs hlen hs h0 h
  unfold mem_Allocator_free__anon_10fd68fdc68d
  -- the freed bytes: `@memset` to `undefined` of the bytes of the items (`sliceAsBytes` before 0.16.0)
  fsym [fun (s : Slice) ra (bs : Array Byte) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) =>
    CAllocSpec.free' h s 2 ra φ bs (by decide) h2 h3]

theorem precise_pos :
    PrecisePos env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs bs hbs hc4 hcap hxs hit hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [remap_spec ctx vtp fns I e φ (_h := h), alignedAlloc_spec ctx vtp fns I e φ (_h := h),
    free_spec ctx vtp fns I e φ (_h := h)]
  all_goals first
    | exact ItemsOk.keep hit ‹keepsPrefix _ _› (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.copy hit (by fsym_arith) (by fsym_arith) (by fsym_arith)

theorem precise_zero :
    PreciseZero env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs hcap hxs hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [alignedAlloc_spec ctx vtp fns I e φ (_h := h)]
  all_goals exact ItemsOk.of_length (by fsym_arith)

attribute [local fsym_arith] List.length_append List.length_singleton List.length_cons List.length_nil

theorem append_pos_cap :
    AppendPos env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_pos ctx vtp fns I e φ (_h := h), growStep]
  all_goals (apply ItemsOk.push v <;> first | assumption | fsym_arith)

-- the store of `v` at item `0` of a new buffer (not a default rule, `Full/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0 in
theorem append_zero_cap :
    AppendZero env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_zero ctx vtp fns I e φ (_h := h), growStep]
  all_goals first
    | exact ItemsOk.push v (ItemsOk.of_length (by fsym_arith)) (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.of_length (by fsym_arith)

/-- `std.ArrayListUnmanaged(u32)` of this translation. -/
def code : ArrayListCode Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := env
  H := array_list_Aligned_u32_null
  hdr := hdrVal
  growth := growthCode.toGrowth
  append := array_list_Aligned_u32_null_append
  pos := append_pos_cap
  zero := append_zero_cap

omit [Ext] in
/-- The capacity formula checked against the translated call in `GrowthCases`. -/
abbrev growth : Growth := growthCode.toGrowth

omit [Ext] in
abbrev growTo (n : Nat) : Nat := growth.growTo n

omit [Ext] in
/-- The list at `p` holds `xs`. -/
def alist (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alist hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alist I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist I φ p xs

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  Hdr.alistCap hdrVal I φ p xs c

omit [Ext] in
/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains. -/
abbrev appendedCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (c : Nat) : Except ErrName Unit → FAssn :=
  Hdr.appendedCap hdrVal I φ growTo p xs v c

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items. -/
abbrev alistBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alistBounded hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives to a list within the bound. -/
abbrev appendedBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32))
    (v : BitVec 32) : Except ErrName Unit → FAssn :=
  Hdr.appendedBounded hdrVal I φ p xs v

omit [Ext] in
theorem appended_eq (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    ∀ x, appended I φ p xs v x = Hdr.appended hdrVal I φ p xs v x
  | .ok _ => rfl
  | .error _ => rfl

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **`append` with the capacity it retains** (P06), `ArrayListCode.append_cap_spec`. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v c r ⋆ vtR vtp fns.toList))) :=
  code.append_cap_spec ctx vtp fns I e φ p xs v c hfit h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation), `ArrayListCode.append_spec`. -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (code.append_spec ctx vtp fns I e φ p xs v hfit h).post fun r _ h => by
    rwa [appended_eq]

/-- **Every `append` keeps the retained capacity within the bound** (P06),
`ArrayListCode.append_bounded`. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistBounded I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedBounded I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  code.append_bounded ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Append

open Lists.Open.V0_16_0.H_6c696e7578

/-- The translation's growth request (from the new length), exact on a full list. -/
abbrev growthCode : Growth.Code := Growth.linux0160

/-- `growCapacity(minimum)` of a full list (`Growth.Code.step`). -/
theorem growStep {P : FAssn} (n : BitVec 64) (h : 0 < n.toNat) :
    FTotalTriple P (StateT.lift (array_list_Aligned_u32_null_growCapacity n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = growthCode.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P) :=
  growthCode.step (n - 1) n (by rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp; omega)

variable [Ext]

/-- The environment's allocator entries of this translation's `Ext`. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  extEnv (fun k => (⟨BitVec.ofNat 6 k⟩ : mem_Alignment)) Ext.call0 Ext.call1 Ext.call2 e

-- BEGIN case instances
/-- The header with the items pointer, length and capacity. The interface checks prove the exact
constructor equation for every supported `Append` translation, including the unlocked
`pointer_stability` on 0.17.1. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_Aligned_u32_null := by
  constructor
  · exact ⟨ptr, len⟩
  · exact cap
  all_goals exact ⟨.unlocked⟩

theorem remap_spec : RemapContract env mem_Allocator.mk mem_Allocator_remap__anon_fdce5ddbfdcf := by
  intro ctx vtp fns I e φ s n bs hlen hs h0 hn hfit h
  unfold mem_Allocator_remap__anon_fdce5ddbfdcf
  fsym [CAllocSpec.remap h]

theorem alignedAlloc_spec :
    AlignedAllocContract env mem_Allocator.mk mem_Allocator_alignedAlloc__anon_0b20c0554625 := by
  intro ctx vtp fns I e φ n hfit h
  fsym [CAllocSpec.alloc h]

theorem free_spec : FreeContract env mem_Allocator.mk mem_Allocator_free__anon_10fd68fdc68d := by
  intro ctx vtp fns I e φ s bs hlen hs h0 h
  unfold mem_Allocator_free__anon_10fd68fdc68d
  -- the freed bytes: `@memset` to `undefined` of the bytes of the items (`sliceAsBytes` before 0.16.0)
  fsym [fun (s : Slice) ra (bs : Array Byte) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) =>
    CAllocSpec.free' h s 2 ra φ bs (by decide) h2 h3]

theorem precise_pos :
    PrecisePos env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs bs hbs hc4 hcap hxs hit hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [remap_spec ctx vtp fns I e φ (_h := h), alignedAlloc_spec ctx vtp fns I e φ (_h := h),
    free_spec ctx vtp fns I e φ (_h := h)]
  all_goals first
    | exact ItemsOk.keep hit ‹keepsPrefix _ _› (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.copy hit (by fsym_arith) (by fsym_arith) (by fsym_arith)

theorem precise_zero :
    PreciseZero env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs hcap hxs hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [alignedAlloc_spec ctx vtp fns I e φ (_h := h)]
  all_goals exact ItemsOk.of_length (by fsym_arith)

attribute [local fsym_arith] List.length_append List.length_singleton List.length_cons List.length_nil

theorem append_pos_cap :
    AppendPos env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_pos ctx vtp fns I e φ (_h := h), growStep]
  all_goals (apply ItemsOk.push v <;> first | assumption | fsym_arith)

-- the store of `v` at item `0` of a new buffer (not a default rule, `Full/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0 in
theorem append_zero_cap :
    AppendZero env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_zero ctx vtp fns I e φ (_h := h), growStep]
  all_goals first
    | exact ItemsOk.push v (ItemsOk.of_length (by fsym_arith)) (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.of_length (by fsym_arith)

/-- `std.ArrayListUnmanaged(u32)` of this translation. -/
def code : ArrayListCode Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := env
  H := array_list_Aligned_u32_null
  hdr := hdrVal
  growth := growthCode.toGrowth
  append := array_list_Aligned_u32_null_append
  pos := append_pos_cap
  zero := append_zero_cap

omit [Ext] in
/-- The capacity formula checked against the translated call in `GrowthCases`. -/
abbrev growth : Growth := growthCode.toGrowth

omit [Ext] in
abbrev growTo (n : Nat) : Nat := growth.growTo n

omit [Ext] in
/-- The list at `p` holds `xs`. -/
def alist (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alist hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alist I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist I φ p xs

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  Hdr.alistCap hdrVal I φ p xs c

omit [Ext] in
/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains. -/
abbrev appendedCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (c : Nat) : Except ErrName Unit → FAssn :=
  Hdr.appendedCap hdrVal I φ growTo p xs v c

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items. -/
abbrev alistBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alistBounded hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives to a list within the bound. -/
abbrev appendedBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32))
    (v : BitVec 32) : Except ErrName Unit → FAssn :=
  Hdr.appendedBounded hdrVal I φ p xs v

omit [Ext] in
theorem appended_eq (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    ∀ x, appended I φ p xs v x = Hdr.appended hdrVal I φ p xs v x
  | .ok _ => rfl
  | .error _ => rfl

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **`append` with the capacity it retains** (P06), `ArrayListCode.append_cap_spec`. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v c r ⋆ vtR vtp fns.toList))) :=
  code.append_cap_spec ctx vtp fns I e φ p xs v c hfit h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation), `ArrayListCode.append_spec`. -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (code.append_spec ctx vtp fns I e φ p xs v hfit h).post fun r _ h => by
    rwa [appended_eq]

/-- **Every `append` keeps the retained capacity within the bound** (P06),
`ArrayListCode.append_bounded`. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistBounded I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedBounded I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  code.append_bounded ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Append

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Append

open Lists.Open.V0_17_1.H_6c696e7578

/-- The translation's growth request (from the new length), exact on a full list. -/
abbrev growthCode : Growth.Code := Growth.linux0171

/-- `growCapacity(minimum)` of a full list (`Growth.Code.step`). -/
theorem growStep {P : FAssn} (n : BitVec 64) (h : 0 < n.toNat) :
    FTotalTriple P (StateT.lift (array_list_Aligned_u32_null_growCapacity n) : MemM (BitVec 64))
      (fun g => ⟪g.toNat = growthCode.growTo n.toNat ∧ n.toNat ≤ g.toNat⟫ ⋆ P) :=
  growthCode.step (n - 1) n (by rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp; omega)

variable [Ext]

/-- The environment's allocator entries of this translation's `Ext`. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  extEnv (fun k => (⟨BitVec.ofNat 6 k⟩ : mem_Alignment)) Ext.call0 Ext.call1 Ext.call2 e

-- BEGIN case instances
/-- The header with the items pointer, length and capacity. The interface checks prove the exact
constructor equation for every supported `Append` translation, including the unlocked
`pointer_stability` on 0.17.1. -/
abbrev hdrVal (ptr : Ptr) (len cap : BitVec 64) : array_list_Aligned_u32_null := by
  constructor
  · exact ⟨ptr, len⟩
  · exact cap
  all_goals exact ⟨.unlocked⟩

theorem remap_spec : RemapContract env mem_Allocator.mk mem_Allocator_remap__anon_fdce5ddbfdcf := by
  intro ctx vtp fns I e φ s n bs hlen hs h0 hn hfit h
  unfold mem_Allocator_remap__anon_fdce5ddbfdcf
  fsym [CAllocSpec.remap h]

theorem alignedAlloc_spec :
    AlignedAllocContract env mem_Allocator.mk mem_Allocator_alignedAlloc__anon_0b20c0554625 := by
  intro ctx vtp fns I e φ n hfit h
  fsym [CAllocSpec.alloc h]

theorem free_spec : FreeContract env mem_Allocator.mk mem_Allocator_free__anon_10fd68fdc68d := by
  intro ctx vtp fns I e φ s bs hlen hs h0 h
  unfold mem_Allocator_free__anon_10fd68fdc68d
  -- the freed bytes: `@memset` to `undefined` of the bytes of the items (`sliceAsBytes` before 0.16.0)
  fsym [fun (s : Slice) ra (bs : Array Byte) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) =>
    CAllocSpec.free' h s 2 ra φ bs (by decide) h2 h3]

theorem precise_pos :
    PrecisePos env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs bs hbs hc4 hcap hxs hit hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [remap_spec ctx vtp fns I e φ (_h := h), alignedAlloc_spec ctx vtp fns I e φ (_h := h),
    free_spec ctx vtp fns I e φ (_h := h)]
  all_goals first
    | exact ItemsOk.keep hit ‹keepsPrefix _ _› (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.copy hit (by fsym_arith) (by fsym_arith) (by fsym_arith)

theorem precise_zero :
    PreciseZero env mem_Allocator.mk hdrVal array_list_Aligned_u32_null_ensureTotalCapacityPrecise := by
  intro ctx vtp fns I e φ p ptr len cap g xs hcap hxs hle hg hfit h
  unfold array_list_Aligned_u32_null_ensureTotalCapacityPrecise
  fsym [alignedAlloc_spec ctx vtp fns I e φ (_h := h)]
  all_goals exact ItemsOk.of_length (by fsym_arith)

attribute [local fsym_arith] List.length_append List.length_singleton List.length_cons List.length_nil

theorem append_pos_cap :
    AppendPos env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hlen hle hc4 hcap hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_pos ctx vtp fns I e φ (_h := h), growStep]
  all_goals (apply ItemsOk.push v <;> first | assumption | fsym_arith)

-- the store of `v` at item `0` of a new buffer (not a default rule, `Full/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0 in
theorem append_zero_cap :
    AppendZero env mem_Allocator.mk hdrVal growthCode.growTo array_list_Aligned_u32_null_append := by
  intro ctx vtp fns I e φ p ptr len cap xs v hcap hlen hle hfit h
  simp only [buf, hcap, ↓reduceIte]
  unfold array_list_Aligned_u32_null_append array_list_Aligned_u32_null_addOne
    array_list_Aligned_u32_null_ensureTotalCapacity
  fsym [precise_zero ctx vtp fns I e φ (_h := h), growStep]
  all_goals first
    | exact ItemsOk.push v (ItemsOk.of_length (by fsym_arith)) (by fsym_arith) (by fsym_arith)
    | exact ItemsOk.of_length (by fsym_arith)

/-- `std.ArrayListUnmanaged(u32)` of this translation. -/
def code : ArrayListCode Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := env
  H := array_list_Aligned_u32_null
  hdr := hdrVal
  growth := growthCode.toGrowth
  append := array_list_Aligned_u32_null_append
  pos := append_pos_cap
  zero := append_zero_cap

omit [Ext] in
/-- The capacity formula checked against the translated call in `GrowthCases`. -/
abbrev growth : Growth := growthCode.toGrowth

omit [Ext] in
abbrev growTo (n : Nat) : Nat := growth.growTo n

omit [Ext] in
/-- The list at `p` holds `xs`. -/
def alist (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alist hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives: the list with `v` at the end, or `error.OutOfMemory` and the list as it
was. -/
def appended (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    Except ErrName Unit → FAssn
  | .ok _ => alist I φ p (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ alist I φ p xs

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of exactly `c` items. -/
abbrev alistCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (c : Nat) : FAssn :=
  Hdr.alistCap hdrVal I φ p xs c

omit [Ext] in
/-- What `append` to the list `xs` of capacity `c` gives, with the capacity it retains. -/
abbrev appendedCap (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (c : Nat) : Except ErrName Unit → FAssn :=
  Hdr.appendedCap hdrVal I φ growTo p xs v c

omit [Ext] in
/-- The list at `p` holds `xs` in a buffer of at most `capBound xs.length` items. -/
abbrev alistBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Hdr.alistBounded hdrVal I φ p xs

omit [Ext] in
/-- What `append` gives to a list within the bound. -/
abbrev appendedBounded (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32))
    (v : BitVec 32) : Except ErrName Unit → FAssn :=
  Hdr.appendedBounded hdrVal I φ p xs v

omit [Ext] in
theorem appended_eq (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) :
    ∀ x, appended I φ p xs v x = Hdr.appended hdrVal I φ p xs v x
  | .ok _ => rfl
  | .error _ => rfl

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-- **`append` with the capacity it retains** (P06), `ArrayListCode.append_cap_spec`. -/
theorem append_cap_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32) (c : Nat)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistCap I φ p xs c ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedCap I φ p xs v c r ⋆ vtR vtp fns.toList))) :=
  code.append_cap_spec ctx vtp fns I e φ p xs v c hfit h

/-- **`append`** takes a fee and gives `xs ++ [v]`, or `error.OutOfMemory` and the same list,
and the fee back, for every allocator that meets the contract and takes the request of the grown
capacity (`growTo`, in every translation), `ArrayListCode.append_spec`. -/
theorem append_spec (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alist I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appended I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  (code.append_spec ctx vtp fns I e φ p xs v hfit h).post fun r _ h => by
    rwa [appended_eq]

/-- **Every `append` keeps the retained capacity within the bound** (P06),
`ArrayListCode.append_bounded`. -/
theorem append_bounded (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ (alistBounded I φ p xs ⋆ vtR vtp fns.toList)))
      (array_list_Aligned_u32_null_append p ⟨ctx, vtp⟩ v)
      (fun r => I.own ⋆ (I.fee φ ⋆ (appendedBounded I φ p xs v r ⋆ vtR vtp fns.toList))) :=
  code.append_bounded ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Append
