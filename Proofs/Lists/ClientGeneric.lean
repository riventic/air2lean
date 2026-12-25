import Proofs.Lists.Grants

/-!
# The client of the list functions, once for every translation

The client of `Proofs/Lists/Client.lean` over any `push`, `freeAll` and `reverse` (`pushAllWith`,
`buildWith`, `buildThenFreeWith`), with its specifications proved once from the contracts of the
three functions: `push` as `Lists.Alloc.push_spec` states it, `freeAll` as `freeAll_spec` and
`reverse` as `Lists.Linked.reverse_thread`, for the allocator's invariant `I`, the fee `φ`, any
node `N` and any frame `R` (the vtable). The client of a translation is this one over its three
functions, and its specifications are these over their theorems: the public translation's
(`Proofs/Lists/Client.lean`) and each Open interface case's that claims the allocator proofs
(`Proofs/Lists/ClientCases.lean`). This module names no translation.
-/

namespace Lists.Client

open Zig Zig.FAssn
open Lists.Alloc (fees fees_add fees_succ pushedOr)

/-- What a client of the allocator at `⟨ctx, vtp⟩` starts and ends with: the allocator's state,
`k` fees and the vtable, in the plain mode. -/
abbrev pre (I : FAllocInv) (φ : Frac) (vtp : Ptr) (fns : VTableFns) (k : Nat) : FAssn :=
  I.own ⋆ (fees I φ k ⋆ vtR vtp fns.toList) ⋆ plain

/-- What a build returns: the list of `xs` over the nodes `N`, or `error.OutOfMemory` and the fee of
every item back. -/
def builtOf (N : Ptr → BitVec 32 → Option Ptr → FAssn) (I : FAllocInv) (φ : Frac)
    (xs : List (BitVec 32)) : Except ErrName (Option Ptr) → FAssn
  | .ok hd => listSeg N hd none xs
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ fees I φ xs.length

/-- How `buildThenFree` can end: `ok`, or `error.OutOfMemory`. -/
def Ended (r : Except ErrName Unit) : Prop := r = .ok () ∨ r = .error "OutOfMemory"

/-! ## The client -/

section Client

variable {Tgt : Type} (push : Option Ptr → BitVec 32 → ConcM Tgt (Except ErrName Ptr))
  (freeAll : Option Ptr → ConcM Tgt Unit) (reverse : Option Ptr → MemM (Option Ptr))

/-- Push the items of `xs` on `hd` with `push`. If one fails, free the list built so far with
`freeAll` and return the error. -/
def pushAllWith : Option Ptr → List (BitVec 32) → ConcM Tgt (Except ErrName (Option Ptr))
  | hd, [] => pure (.ok hd)
  | hd, v :: vs => do
    match ← push hd v with
    | .error e => do freeAll hd; pure (.error e)
    | .ok p => pushAllWith (some p) vs

/-- Build the list of `xs`: push every item, then `reverse`. -/
def buildWith (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName (Option Ptr)) := do
  match ← pushAllWith push freeAll none xs with
  | .error e => pure (.error e)
  | .ok hd => pure (.ok (← ConcM.liftMem (reverse hd)))

/-- Build the list of `xs`, then free it with `freeAll`. -/
def buildThenFreeWith (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName Unit) := do
  match ← buildWith push freeAll reverse xs with
  | .error e => pure (.error e)
  | .ok hd => do freeAll hd; pure (.ok ())

/-! ## Specifications -/

variable {push freeAll reverse} {N : Ptr → BitVec 32 → Option Ptr → FAssn} {I : FAllocInv}
  {φ : Frac} {R : FAssn}
  (hpush : ∀ (next : Option Ptr) (v : BitVec 32),
    CTriple (I.own ⋆ (I.fee φ ⋆ R) ⋆ plain) (push next v)
      (fun r => I.own ⋆ (pushedOr (N · v next) I φ r ⋆ R) ⋆ plain))
  (hfree : ∀ (hd : Option Ptr) (xs : List (BitVec 32)),
    CTriple (I.own ⋆ (listSeg N hd none xs ⋆ R) ⋆ plain) (freeAll hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ R) ⋆ plain))

include hpush hfree

/-- `pushAllWith` on a list of `ys`, with a fee for each item of `xs`, returns the list of `xs`
reversed in front of `ys`, or `error.OutOfMemory` with every node given back, including the ones
of `ys`, and every fee back. -/
theorem pushAllWith_spec (xs ys : List (BitVec 32)) (hd : Option Ptr) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ (listSeg N hd none ys ⋆ R)) ⋆ plain)
      (pushAllWith push freeAll hd xs)
      (fun r => I.own ⋆ (builtOf N I φ (xs.reverse ++ ys) r ⋆ R) ⋆ plain) := by
  induction xs generalizing hd ys with
  | nil => exact CTriple.ret' _ fun _ hr => sep_mono_right (fun _ hr =>
      sep_mono_left (fun _ hr => Zig.sep_emp.mp (sep_comm hr)) hr) hr
  | cons v vs ih =>
    rw [pushAllWith]
    refine CTriple.bind (((hpush hd v).frame (R := fees I φ vs.length ⋆ listSeg N hd none ys)).pre
      fun _ hr => ac_cast hr (by simp only [List.length_cons, fees_succ]; ac_rfl)) fun r => ?_
    cases r with
    | error e' =>
      -- `error.OutOfMemory`: the list built so far goes back to the allocator
      dsimp only [pushedOr]
      refine CTriple.pre (P := ⟪e' = "OutOfMemory"⟫ ⋆ ((I.own ⋆ (listSeg N hd none ys ⋆
          (R ⋆ (I.fee φ ⋆ fees I φ vs.length)))) ⋆ plain))
        (CTriple.lift fun he => ?_) fun _ hr => ac_cast hr (by ac_rfl)
      refine CTriple.bind ((hfree hd ys).frame (R := I.fee φ ⋆ fees I φ vs.length) |>.pre
        fun _ hr => ac_cast hr (by ac_rfl)) fun _ => CTriple.ret' _ fun _ hr => ?_
      dsimp only [builtOf]
      have e : ((v :: vs).reverse ++ ys).length = (vs.length + 1) + ys.length := by simp; omega
      rw [e, fees_add, fees_succ]
      exact ac_cast (Zig.sep_lift.mpr ⟨he, hr⟩ : (⟪e' = "OutOfMemory"⟫ ⋆ _) _) (by ac_rfl)
    | ok p =>
      -- the new node is the head of the list of `v :: ys`
      dsimp only [pushedOr]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      refine (ih (v :: ys) (some p)).pre fun _ hr => ?_
      have hr' : (I.own ⋆ (fees I φ vs.length ⋆ ((N p v hd ⋆ listSeg N hd none ys) ⋆ R)) ⋆
          plain) _ :=
        ac_cast hr (by ac_rfl)
      exact sep_mono_right (fun _ h' => sep_mono_left (fun _ h' => sep_mono_right (fun _ h' =>
        sep_mono_left (fun _ h'' => ⟨p, hd, Zig.sep_lift.mpr ⟨rfl, h''⟩⟩) h') h') h') hr'

variable (hrev : ∀ (hd : Option Ptr) (xs : List (BitVec 32)),
  FTTotalTriple (listSeg N hd none xs ⋆ plain) (reverse hd) (fun r => listSeg N r none xs.reverse ⋆ plain))

include hrev

/-- `buildWith`, with a fee for each item of `xs`, returns the list of the items of `xs`, in
order, or `error.OutOfMemory` and the fees: on that path every node it allocated is given back. -/
theorem buildWith_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ R) ⋆ plain) (buildWith push freeAll reverse xs)
      (fun r => I.own ⋆ (builtOf N I φ xs r ⋆ R) ⋆ plain) := by
  refine CTriple.bind ((pushAllWith_spec hpush hfree xs [] none).pre fun _ hr =>
    sep_mono_right (fun _ h' => sep_mono_left (fun _ h' => sep_mono_right (fun _ h' =>
      ac_cast (Zig.sep_lift.mpr ⟨rfl, h'⟩ : (⟪(none : Option Ptr) = none⟫ ⋆ R) _) rfl) h') h') hr)
    fun r => ?_
  cases r with
  | error e' =>
    exact CTriple.ret' _ fun _ hr => by
      simpa only [builtOf, List.append_nil, List.length_reverse] using hr
  | ok hd =>
    refine CTriple.bind (CTriple.liftMem (((hrev hd (xs.reverse ++ [])).toPartial.frame
      (R := I.own ⋆ R)).pre fun _ hr => ?_))
      fun r => CTriple.ret' _ fun _ hr => ?_
    · exact ac_cast hr (by dsimp only [builtOf]; ac_rfl)
    · simp only [List.append_nil, List.reverse_reverse] at hr
      exact ac_cast hr (by dsimp only [builtOf]; ac_rfl)

/-- `buildThenFreeWith` returns `ok` or `error.OutOfMemory`, and the caller owns what it owned
before: the allocator's state, the fees and the frame. -/
theorem buildThenFreeWith_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ R) ⋆ plain) (buildThenFreeWith push freeAll reverse xs)
      (fun r => ⟪Ended r⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ R) ⋆ plain)) := by
  refine CTriple.bind (buildWith_spec hpush hfree hrev xs) fun r => ?_
  cases r with
  | error e' =>
    refine CTriple.pre (P := ⟪e' = "OutOfMemory"⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ R) ⋆ plain))
      (CTriple.lift fun he => CTriple.ret' _ fun _ hr => Zig.sep_lift.mpr ⟨Or.inr (by rw [he]), hr⟩)
      fun _ hr => ac_cast hr (by dsimp only [builtOf]; ac_rfl)
  | ok hd =>
    exact CTriple.bind ((hfree hd xs).pre fun _ hr => by simpa only [builtOf] using hr) fun _ =>
      CTriple.ret' _ fun _ hr => Zig.sep_lift.mpr ⟨Or.inl rfl, ac_cast hr (by ac_rfl)⟩

end Client

end Lists.Client
