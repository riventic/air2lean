import Proofs.Lists.AllocCases
import Proofs.Lists.AppendCases
import Proofs.Lists.ContainerGeneric

/-!
# The two verified containers for each Open interface case with its own translation

The instances of `SeqImpl` (`Proofs/Lists/ContainerGeneric.lean`) of `Proofs/Lists/Container.lean`,
with the same statements, over each Open interface case's own translation
(Proofs/Lists/Open/V…/H_…/Gen.lean, Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on Linux,
docs/interfaces.md): that case's linked list from its `push_spec`
(Proofs/Lists/AllocCases.lean) and its `std.ArrayListUnmanaged(u32)` from its `append_spec`
(Proofs/Lists/AppendCases.lean). Each block is the public module's, copied by
`scripts/gen-integrity.py write-instances` and checked by `scripts/gen-integrity.py instances`,
which requires one block per case.
-/

open Zig Zig.FAssn

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Container

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc (list node pushed)
open Lists.Alloc (pushedOr pushRoom fees)
open Lists.Container (Added SeqImpl)

-- BEGIN case instances
-- The instances use the generated operations through their contracts only (`push_room`,
-- `append_spec`), never their bodies. Sealed, elaboration cannot unfold a body either: over the
-- 0.16.0 translation, elaborating `push_room` evaluated `push`'s body in `whnf` (into the
-- allocator call) past the heartbeat limit. The contracts are applied in explicit mode, with `_`
-- for the environment, for the reason `Alloc.push_room` applies `push_grant` so (the comment
-- there).
attribute [local irreducible] push array_list_Aligned_u32_null_append

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## The linked list -/

omit [Ext] in
/-- The linked list at `hd` holds `xs`, last item first. -/
def LList (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  list I φ hd xs.reverse

/-- The generated `push`, with the new head as the handle. -/
def linkedAdd (a : mem_Allocator) (hd : Option Ptr) (v : BitVec 32) :
    ConcM Tgt (Except ErrName (Option Ptr)) := do
  match ← push a hd v with
  | .ok p => pure (.ok (some p))
  | .error e => pure (.error e)

theorem linkedAdd_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (hd : Option Ptr)
    (xs : List (BitVec 32)) (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ (room κ k ⋆ unmetered))
      (linkedAdd ⟨ctx, vtp⟩ hd v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (LList I φ) hd xs v r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  refine CTriple.bind ((CTriple.frame (R := LList I φ hd xs ⋆ unmetered)
    (@Alloc.push_room _ ctx vtp fns I e φ κ k hk hd v hfit h)).pre
    fun _ h => ac_cast h (by ac_rfl)) fun r => ?_
  cases r with
  | ok p =>
    refine CTriple.ret' _ fun _ h => ?_
    have h' : ((I.own ⋆ ((node I φ p v hd ⋆ list I φ hd xs.reverse) ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) _ :=
      ac_cast h (by simp only [pushedOr, LList]; ac_rfl)
    refine sep_mono_left (fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ h => ?_) h) h) h'
    show list I φ (some p) (xs ++ [v]).reverse _
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨p, hd, sep_lift.mpr ⟨rfl, h⟩⟩
  | error e =>
    refine CTriple.ret' _ fun _ h => ?_
    simp only [pushedOr] at h
    exact ac_cast h (by simp only [Added]; ac_rfl)

/-- The linked list as a `SeqImpl`. -/
def linkedSeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Option Ptr
  Rep := LList
  Room I _ := I.fits (Enc.size Node) (Enc.log2Align Node)
  addRoom _ := pushRoom
  add := linkedAdd
  add_spec _ _ ctx vtp fns I e φ hd xs v hk hfit h := linkedAdd_spec ctx vtp fns I e φ hk hd xs v hfit h

/-! ## `std.ArrayListUnmanaged(u32)` -/

/-- The generated `append`; the handle is the header pointer. -/
def arrayAdd (a : mem_Allocator) (p : Ptr) (v : BitVec 32) : ConcM Tgt (Except ErrName Ptr) := do
  match ← array_list_Aligned_u32_null_append p a v with
  | .ok _ => pure (.ok p)
  | .error e => pure (.error e)

omit [Ext] in
/-- The array list at `p` holds `xs`, with the fee of each item. -/
def AList (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Append.alist I φ p xs ⋆ fees I φ xs.length

theorem arrayAdd_spec {R : FAssn} (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * Append.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ R)
      (arrayAdd ⟨ctx, vtp⟩ p v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (AList I φ) p xs v r ⋆ vtR vtp fns.toList)) ⋆ R) :=
  CTriple.bind ((CTriple.frame (R := fees I φ xs.length ⋆ R)
    (@Append.append_spec _ ctx vtp fns I e φ p xs v hfit h)).pre
    fun _ h => ac_cast h (by simp only [AList]; ac_rfl)) fun r => by
    cases r with
    | ok =>
      -- `append` gives the fee back: the list keeps it with the new item
      have e : fees I φ (xs ++ [v]).length = (I.fee φ ⋆ fees I φ xs.length) := by
        rw [List.length_append, List.length_singleton]; rfl
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList, e]; ac_rfl)
    | error =>
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList]; ac_rfl)

/-- `std.ArrayListUnmanaged(u32)` as a `SeqImpl`. -/
def arraySeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Ptr
  Rep := AList
  Room I xs := I.fits (4 * Append.growTo (xs.length + 1)) 2
  addRoom _ := 0
  add := arrayAdd
  add_spec _ _ ctx vtp fns I e φ p xs v _ hfit h := arrayAdd_spec ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Container

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc (list node pushed)
open Lists.Alloc (pushedOr pushRoom fees)
open Lists.Container (Added SeqImpl)

-- BEGIN case instances
-- The instances use the generated operations through their contracts only (`push_room`,
-- `append_spec`), never their bodies. Sealed, elaboration cannot unfold a body either: over the
-- 0.16.0 translation, elaborating `push_room` evaluated `push`'s body in `whnf` (into the
-- allocator call) past the heartbeat limit. The contracts are applied in explicit mode, with `_`
-- for the environment, for the reason `Alloc.push_room` applies `push_grant` so (the comment
-- there).
attribute [local irreducible] push array_list_Aligned_u32_null_append

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## The linked list -/

omit [Ext] in
/-- The linked list at `hd` holds `xs`, last item first. -/
def LList (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  list I φ hd xs.reverse

/-- The generated `push`, with the new head as the handle. -/
def linkedAdd (a : mem_Allocator) (hd : Option Ptr) (v : BitVec 32) :
    ConcM Tgt (Except ErrName (Option Ptr)) := do
  match ← push a hd v with
  | .ok p => pure (.ok (some p))
  | .error e => pure (.error e)

theorem linkedAdd_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (hd : Option Ptr)
    (xs : List (BitVec 32)) (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ (room κ k ⋆ unmetered))
      (linkedAdd ⟨ctx, vtp⟩ hd v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (LList I φ) hd xs v r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  refine CTriple.bind ((CTriple.frame (R := LList I φ hd xs ⋆ unmetered)
    (@Alloc.push_room _ ctx vtp fns I e φ κ k hk hd v hfit h)).pre
    fun _ h => ac_cast h (by ac_rfl)) fun r => ?_
  cases r with
  | ok p =>
    refine CTriple.ret' _ fun _ h => ?_
    have h' : ((I.own ⋆ ((node I φ p v hd ⋆ list I φ hd xs.reverse) ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) _ :=
      ac_cast h (by simp only [pushedOr, LList]; ac_rfl)
    refine sep_mono_left (fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ h => ?_) h) h) h'
    show list I φ (some p) (xs ++ [v]).reverse _
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨p, hd, sep_lift.mpr ⟨rfl, h⟩⟩
  | error e =>
    refine CTriple.ret' _ fun _ h => ?_
    simp only [pushedOr] at h
    exact ac_cast h (by simp only [Added]; ac_rfl)

/-- The linked list as a `SeqImpl`. -/
def linkedSeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Option Ptr
  Rep := LList
  Room I _ := I.fits (Enc.size Node) (Enc.log2Align Node)
  addRoom _ := pushRoom
  add := linkedAdd
  add_spec _ _ ctx vtp fns I e φ hd xs v hk hfit h := linkedAdd_spec ctx vtp fns I e φ hk hd xs v hfit h

/-! ## `std.ArrayListUnmanaged(u32)` -/

/-- The generated `append`; the handle is the header pointer. -/
def arrayAdd (a : mem_Allocator) (p : Ptr) (v : BitVec 32) : ConcM Tgt (Except ErrName Ptr) := do
  match ← array_list_Aligned_u32_null_append p a v with
  | .ok _ => pure (.ok p)
  | .error e => pure (.error e)

omit [Ext] in
/-- The array list at `p` holds `xs`, with the fee of each item. -/
def AList (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Append.alist I φ p xs ⋆ fees I φ xs.length

theorem arrayAdd_spec {R : FAssn} (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * Append.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ R)
      (arrayAdd ⟨ctx, vtp⟩ p v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (AList I φ) p xs v r ⋆ vtR vtp fns.toList)) ⋆ R) :=
  CTriple.bind ((CTriple.frame (R := fees I φ xs.length ⋆ R)
    (@Append.append_spec _ ctx vtp fns I e φ p xs v hfit h)).pre
    fun _ h => ac_cast h (by simp only [AList]; ac_rfl)) fun r => by
    cases r with
    | ok =>
      -- `append` gives the fee back: the list keeps it with the new item
      have e : fees I φ (xs ++ [v]).length = (I.fee φ ⋆ fees I φ xs.length) := by
        rw [List.length_append, List.length_singleton]; rfl
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList, e]; ac_rfl)
    | error =>
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList]; ac_rfl)

/-- `std.ArrayListUnmanaged(u32)` as a `SeqImpl`. -/
def arraySeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Ptr
  Rep := AList
  Room I xs := I.fits (4 * Append.growTo (xs.length + 1)) 2
  addRoom _ := 0
  add := arrayAdd
  add_spec _ _ ctx vtp fns I e φ p xs v _ hfit h := arrayAdd_spec ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Container

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc (list node pushed)
open Lists.Alloc (pushedOr pushRoom fees)
open Lists.Container (Added SeqImpl)

-- BEGIN case instances
-- The instances use the generated operations through their contracts only (`push_room`,
-- `append_spec`), never their bodies. Sealed, elaboration cannot unfold a body either: over the
-- 0.16.0 translation, elaborating `push_room` evaluated `push`'s body in `whnf` (into the
-- allocator call) past the heartbeat limit. The contracts are applied in explicit mode, with `_`
-- for the environment, for the reason `Alloc.push_room` applies `push_grant` so (the comment
-- there).
attribute [local irreducible] push array_list_Aligned_u32_null_append

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## The linked list -/

omit [Ext] in
/-- The linked list at `hd` holds `xs`, last item first. -/
def LList (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  list I φ hd xs.reverse

/-- The generated `push`, with the new head as the handle. -/
def linkedAdd (a : mem_Allocator) (hd : Option Ptr) (v : BitVec 32) :
    ConcM Tgt (Except ErrName (Option Ptr)) := do
  match ← push a hd v with
  | .ok p => pure (.ok (some p))
  | .error e => pure (.error e)

theorem linkedAdd_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (hd : Option Ptr)
    (xs : List (BitVec 32)) (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ (room κ k ⋆ unmetered))
      (linkedAdd ⟨ctx, vtp⟩ hd v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (LList I φ) hd xs v r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  refine CTriple.bind ((CTriple.frame (R := LList I φ hd xs ⋆ unmetered)
    (@Alloc.push_room _ ctx vtp fns I e φ κ k hk hd v hfit h)).pre
    fun _ h => ac_cast h (by ac_rfl)) fun r => ?_
  cases r with
  | ok p =>
    refine CTriple.ret' _ fun _ h => ?_
    have h' : ((I.own ⋆ ((node I φ p v hd ⋆ list I φ hd xs.reverse) ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) _ :=
      ac_cast h (by simp only [pushedOr, LList]; ac_rfl)
    refine sep_mono_left (fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ h => ?_) h) h) h'
    show list I φ (some p) (xs ++ [v]).reverse _
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨p, hd, sep_lift.mpr ⟨rfl, h⟩⟩
  | error e =>
    refine CTriple.ret' _ fun _ h => ?_
    simp only [pushedOr] at h
    exact ac_cast h (by simp only [Added]; ac_rfl)

/-- The linked list as a `SeqImpl`. -/
def linkedSeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Option Ptr
  Rep := LList
  Room I _ := I.fits (Enc.size Node) (Enc.log2Align Node)
  addRoom _ := pushRoom
  add := linkedAdd
  add_spec _ _ ctx vtp fns I e φ hd xs v hk hfit h := linkedAdd_spec ctx vtp fns I e φ hk hd xs v hfit h

/-! ## `std.ArrayListUnmanaged(u32)` -/

/-- The generated `append`; the handle is the header pointer. -/
def arrayAdd (a : mem_Allocator) (p : Ptr) (v : BitVec 32) : ConcM Tgt (Except ErrName Ptr) := do
  match ← array_list_Aligned_u32_null_append p a v with
  | .ok _ => pure (.ok p)
  | .error e => pure (.error e)

omit [Ext] in
/-- The array list at `p` holds `xs`, with the fee of each item. -/
def AList (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Append.alist I φ p xs ⋆ fees I φ xs.length

theorem arrayAdd_spec {R : FAssn} (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * Append.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ R)
      (arrayAdd ⟨ctx, vtp⟩ p v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (AList I φ) p xs v r ⋆ vtR vtp fns.toList)) ⋆ R) :=
  CTriple.bind ((CTriple.frame (R := fees I φ xs.length ⋆ R)
    (@Append.append_spec _ ctx vtp fns I e φ p xs v hfit h)).pre
    fun _ h => ac_cast h (by simp only [AList]; ac_rfl)) fun r => by
    cases r with
    | ok =>
      -- `append` gives the fee back: the list keeps it with the new item
      have e : fees I φ (xs ++ [v]).length = (I.fee φ ⋆ fees I φ xs.length) := by
        rw [List.length_append, List.length_singleton]; rfl
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList, e]; ac_rfl)
    | error =>
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList]; ac_rfl)

/-- `std.ArrayListUnmanaged(u32)` as a `SeqImpl`. -/
def arraySeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Ptr
  Rep := AList
  Room I xs := I.fits (4 * Append.growTo (xs.length + 1)) 2
  addRoom _ := 0
  add := arrayAdd
  add_spec _ _ ctx vtp fns I e φ p xs v _ hfit h := arrayAdd_spec ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Container

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Container

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc (list node pushed)
open Lists.Alloc (pushedOr pushRoom fees)
open Lists.Container (Added SeqImpl)

-- BEGIN case instances
-- The instances use the generated operations through their contracts only (`push_room`,
-- `append_spec`), never their bodies. Sealed, elaboration cannot unfold a body either: over the
-- 0.16.0 translation, elaborating `push_room` evaluated `push`'s body in `whnf` (into the
-- allocator call) past the heartbeat limit. The contracts are applied in explicit mode, with `_`
-- for the environment, for the reason `Alloc.push_room` applies `push_grant` so (the comment
-- there).
attribute [local irreducible] push array_list_ArrayListAlignedUnmanaged_u32_null_append

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## The linked list -/

omit [Ext] in
/-- The linked list at `hd` holds `xs`, last item first. -/
def LList (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  list I φ hd xs.reverse

/-- The generated `push`, with the new head as the handle. -/
def linkedAdd (a : mem_Allocator) (hd : Option Ptr) (v : BitVec 32) :
    ConcM Tgt (Except ErrName (Option Ptr)) := do
  match ← push a hd v with
  | .ok p => pure (.ok (some p))
  | .error e => pure (.error e)

theorem linkedAdd_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (hd : Option Ptr)
    (xs : List (BitVec 32)) (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (LList I φ hd xs ⋆ vtR vtp fns.toList))) ⋆ (room κ k ⋆ unmetered))
      (linkedAdd ⟨ctx, vtp⟩ hd v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (LList I φ) hd xs v r ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) := by
  refine CTriple.bind ((CTriple.frame (R := LList I φ hd xs ⋆ unmetered)
    (@Alloc.push_room _ ctx vtp fns I e φ κ k hk hd v hfit h)).pre
    fun _ h => ac_cast h (by ac_rfl)) fun r => ?_
  cases r with
  | ok p =>
    refine CTriple.ret' _ fun _ h => ?_
    have h' : ((I.own ⋆ ((node I φ p v hd ⋆ list I φ hd xs.reverse) ⋆ vtR vtp fns.toList)) ⋆
        (room κ k ⋆ unmetered)) _ :=
      ac_cast h (by simp only [pushedOr, LList]; ac_rfl)
    refine sep_mono_left (fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ h => ?_) h) h) h'
    show list I φ (some p) (xs ++ [v]).reverse _
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨p, hd, sep_lift.mpr ⟨rfl, h⟩⟩
  | error e =>
    refine CTriple.ret' _ fun _ h => ?_
    simp only [pushedOr] at h
    exact ac_cast h (by simp only [Added]; ac_rfl)

/-- The linked list as a `SeqImpl`. -/
def linkedSeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Option Ptr
  Rep := LList
  Room I _ := I.fits (Enc.size Node) (Enc.log2Align Node)
  addRoom _ := pushRoom
  add := linkedAdd
  add_spec _ _ ctx vtp fns I e φ hd xs v hk hfit h := linkedAdd_spec ctx vtp fns I e φ hk hd xs v hfit h

/-! ## `std.ArrayListUnmanaged(u32)` -/

/-- The generated `append`; the handle is the header pointer. -/
def arrayAdd (a : mem_Allocator) (p : Ptr) (v : BitVec 32) : ConcM Tgt (Except ErrName Ptr) := do
  match ← array_list_ArrayListAlignedUnmanaged_u32_null_append p a v with
  | .ok _ => pure (.ok p)
  | .error e => pure (.error e)

omit [Ext] in
/-- The array list at `p` holds `xs`, with the fee of each item. -/
def AList (I : FAllocInv) (φ : Frac) (p : Ptr) (xs : List (BitVec 32)) : FAssn :=
  Append.alist I φ p xs ⋆ fees I φ xs.length

theorem arrayAdd_spec {R : FAssn} (p : Ptr) (xs : List (BitVec 32)) (v : BitVec 32)
    (hfit : I.fits (4 * Append.growTo (xs.length + 1)) 2)
    (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I) :
    CTriple ((I.own ⋆ (I.fee φ ⋆ (AList I φ p xs ⋆ vtR vtp fns.toList))) ⋆ R)
      (arrayAdd ⟨ctx, vtp⟩ p v)
      (fun r => (I.own ⋆ (Added (I.fee φ) (AList I φ) p xs v r ⋆ vtR vtp fns.toList)) ⋆ R) :=
  CTriple.bind ((CTriple.frame (R := fees I φ xs.length ⋆ R)
    (@Append.append_spec _ ctx vtp fns I e φ p xs v hfit h)).pre
    fun _ h => ac_cast h (by simp only [AList]; ac_rfl)) fun r => by
    cases r with
    | ok =>
      -- `append` gives the fee back: the list keeps it with the new item
      have e : fees I φ (xs ++ [v]).length = (I.fee φ ⋆ fees I φ xs.length) := by
        rw [List.length_append, List.length_singleton]; rfl
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList, e]; ac_rfl)
    | error =>
      exact CTriple.ret' _ fun _ h => ac_cast h (by simp only [Append.appended, Added, AList]; ac_rfl)

/-- `std.ArrayListUnmanaged(u32)` as a `SeqImpl`. -/
def arraySeq : SeqImpl Tgt where
  A := mem_Allocator
  alloc := mem_Allocator.mk
  env := Alloc.env
  H := Ptr
  Rep := AList
  Room I xs := I.fits (4 * Append.growTo (xs.length + 1)) 2
  addRoom _ := 0
  add := arrayAdd
  add_spec _ _ ctx vtp fns I e φ p xs v _ hfit h := arrayAdd_spec ctx vtp fns I e φ p xs v hfit h
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Container
