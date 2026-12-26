import Proofs.Lists.AllocCases
import Proofs.Lists.LinkedCases
import Proofs.Lists.ClientGeneric
import ZigLean.Sep.Core.Witness

/-!
# The client of the list functions for each Open interface case with its own translation

The definitions and theorems of `Proofs/Lists/Client.lean`, with the same statements, over each
Open interface case's own translation (Proofs/Lists/Open/V…/H_…/Gen.lean, Zig 0.14.1, 0.15.2, 0.16.0
and 0.17.1 on Linux, docs/interfaces.md): the client of
Proofs/Lists/ClientGeneric.lean over that case's `push`, `freeAll` and `reverse`, its
specifications from that case's theorems (Proofs/Lists/AllocCases.lean, LinkedCases.lean), and
the memory-safety properties `NoIllegal` and `NoLeak` over that case's environment. Each block is
the public module's, copied by `scripts/gen-integrity.py write-instances` and checked by
`scripts/gen-integrity.py instances`, which requires one block per case.
-/

open Zig Zig.FAssn

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Client

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc (list)
open Lists.Alloc (fees)
open Lists.Client (pre builtOf Ended pushAllWith buildWith buildThenFreeWith pushAllWith_spec buildWith_spec
  buildThenFreeWith_spec)

-- BEGIN case instances
/-! ## The properties -/

/-- **No use after free, no double free, no invalid free**: for every environment, every
allocator that meets the contract, every memory that holds `pre … k` with any frame, and every
depth, the run of `c` never throws `.illegal`. -/
def NoIllegal (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run ≠ some (.error .illegal)

/-- **No leak**: under the premises of `NoIllegal`, a run that returns ends holding `pre … k`
again, with the same frame. -/
def NoLeak (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ∀ (v : α) (m' : Mem), ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run = some (.ok (v, m')) →
        ∃ r', Holds m' r' rF ∧ pre I φ vtp fns k r'

/-- A client with a `CTriple` from `pre … k`, for every allocator that meets the contract, never
throws `.illegal` (`FTriple.not_illegal`, for every triple). -/
theorem NoIllegal.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      ∃ Q, CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) Q) :
    NoIllegal k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs =>
  have ⟨_, t⟩ := hc ctx vtp fns I e φ hfit h
  (t.toSolo n).not_illegal hh hr hs

/-- A client with a `CTriple` from `pre … k` to `pre … k`, for every allocator that meets the
contract, leaks nothing (`FTriple.holds_of_ok`, for every triple). -/
theorem NoLeak.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) (fun _ => pre I φ vtp fns k)) :
    NoLeak k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs _ _ hrun =>
  have ⟨r', hh', hq, _⟩ := ((hc ctx vtp fns I e φ hfit h).toSolo n).holds_of_ok hh hr hs hrun
  ⟨r', hh', hq⟩

/-- What a build returns: the list of `xs`, or `error.OutOfMemory` and the fee of every item
back. -/
abbrev built (I : FAllocInv) (φ : Frac) (xs : List (BitVec 32)) :
    Except ErrName (Option Ptr) → FAssn :=
  builtOf (Alloc.node I φ) I φ xs

section Client
variable [Ext]

/-! ## The client -/

/-- Push the items of `xs` on `hd` with the generated `push`. If one fails, free the list built
so far with the generated `freeAll` and return the error (`pushAllWith`). -/
def pushAll (a : mem_Allocator) : Option Ptr → List (BitVec 32) →
    ConcM Tgt (Except ErrName (Option Ptr)) :=
  pushAllWith (push a) (freeAll a)

/-- Build the list of `xs`: push every item, then the generated `reverse` (`buildWith`). -/
def build (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName (Option Ptr)) :=
  buildWith (push a) (freeAll a) reverse xs

/-- Build the list of `xs`, then free it with the generated `freeAll` (`buildThenFreeWith`). -/
def buildThenFree (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName Unit) :=
  buildThenFreeWith (push a) (freeAll a) reverse xs

/-! ## Specifications -/

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
  (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
  (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I)

include hfit h

/-! The theorems of `push` and `freeAll` are applied in explicit mode, with `_` for the
environment, for the reason `Alloc.push_spec` applies `push_grant` so (the comment there). -/

/-- `pushAll` on a list of `ys`, with a fee for each item of `xs`, returns the list of `xs`
reversed in front of `ys`, or `error.OutOfMemory` with every node given back, including the ones
of `ys`, and every fee back. -/
theorem pushAll_spec (xs ys : List (BitVec 32)) (hd : Option Ptr) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ (list I φ hd ys ⋆ vtR vtp fns.toList)) ⋆ plain)
      (pushAll ⟨ctx, vtp⟩ hd xs)
      (fun r => I.own ⋆ (built I φ (xs.reverse ++ ys) r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  pushAllWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) xs ys hd

/-- `build`, with a fee for each item of `xs`, returns the list of the items of `xs`, in order,
or `error.OutOfMemory` and the fees: on that path every node it allocated is given back. -/
theorem build_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (build ⟨ctx, vtp⟩ xs)
      (fun r => I.own ⋆ (built I φ xs r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  buildWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

/-- `buildThenFree` returns `ok` or `error.OutOfMemory`, and the caller owns what it owned
before: the allocator's state, the fees and the vtable. -/
theorem buildThenFree_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (buildThenFree ⟨ctx, vtp⟩ xs)
      (fun r => ⟪Ended r⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain)) :=
  buildThenFreeWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

end Client

/-! ## The properties of the client -/

/-- **`buildThenFree` never throws `.illegal`**, for every allocator that meets the contract. -/
theorem buildThenFree_noIllegal (xs : List (BitVec 32)) :
    NoIllegal xs.length (buildThenFree · xs) :=
  NoIllegal.of_spec fun ctx vtp fns I e φ hfit h => ⟨_, buildThenFree_spec ctx vtp fns I e φ hfit h xs⟩

/-- **`buildThenFree` leaks nothing**, on success and on every out-of-memory path. -/
theorem buildThenFree_noLeak (xs : List (BitVec 32)) :
    NoLeak xs.length (buildThenFree · xs) :=
  NoLeak.of_spec fun ctx vtp fns I e φ hfit h =>
    (buildThenFree_spec ctx vtp fns I e φ hfit h xs).post fun _ _ hr => (Zig.sep_lift.mp hr).2
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Client

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Client

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc (list)
open Lists.Alloc (fees)
open Lists.Client (pre builtOf Ended pushAllWith buildWith buildThenFreeWith pushAllWith_spec buildWith_spec
  buildThenFreeWith_spec)

-- BEGIN case instances
/-! ## The properties -/

/-- **No use after free, no double free, no invalid free**: for every environment, every
allocator that meets the contract, every memory that holds `pre … k` with any frame, and every
depth, the run of `c` never throws `.illegal`. -/
def NoIllegal (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run ≠ some (.error .illegal)

/-- **No leak**: under the premises of `NoIllegal`, a run that returns ends holding `pre … k`
again, with the same frame. -/
def NoLeak (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ∀ (v : α) (m' : Mem), ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run = some (.ok (v, m')) →
        ∃ r', Holds m' r' rF ∧ pre I φ vtp fns k r'

/-- A client with a `CTriple` from `pre … k`, for every allocator that meets the contract, never
throws `.illegal` (`FTriple.not_illegal`, for every triple). -/
theorem NoIllegal.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      ∃ Q, CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) Q) :
    NoIllegal k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs =>
  have ⟨_, t⟩ := hc ctx vtp fns I e φ hfit h
  (t.toSolo n).not_illegal hh hr hs

/-- A client with a `CTriple` from `pre … k` to `pre … k`, for every allocator that meets the
contract, leaks nothing (`FTriple.holds_of_ok`, for every triple). -/
theorem NoLeak.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) (fun _ => pre I φ vtp fns k)) :
    NoLeak k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs _ _ hrun =>
  have ⟨r', hh', hq, _⟩ := ((hc ctx vtp fns I e φ hfit h).toSolo n).holds_of_ok hh hr hs hrun
  ⟨r', hh', hq⟩

/-- What a build returns: the list of `xs`, or `error.OutOfMemory` and the fee of every item
back. -/
abbrev built (I : FAllocInv) (φ : Frac) (xs : List (BitVec 32)) :
    Except ErrName (Option Ptr) → FAssn :=
  builtOf (Alloc.node I φ) I φ xs

section Client
variable [Ext]

/-! ## The client -/

/-- Push the items of `xs` on `hd` with the generated `push`. If one fails, free the list built
so far with the generated `freeAll` and return the error (`pushAllWith`). -/
def pushAll (a : mem_Allocator) : Option Ptr → List (BitVec 32) →
    ConcM Tgt (Except ErrName (Option Ptr)) :=
  pushAllWith (push a) (freeAll a)

/-- Build the list of `xs`: push every item, then the generated `reverse` (`buildWith`). -/
def build (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName (Option Ptr)) :=
  buildWith (push a) (freeAll a) reverse xs

/-- Build the list of `xs`, then free it with the generated `freeAll` (`buildThenFreeWith`). -/
def buildThenFree (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName Unit) :=
  buildThenFreeWith (push a) (freeAll a) reverse xs

/-! ## Specifications -/

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
  (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
  (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I)

include hfit h

/-! The theorems of `push` and `freeAll` are applied in explicit mode, with `_` for the
environment, for the reason `Alloc.push_spec` applies `push_grant` so (the comment there). -/

/-- `pushAll` on a list of `ys`, with a fee for each item of `xs`, returns the list of `xs`
reversed in front of `ys`, or `error.OutOfMemory` with every node given back, including the ones
of `ys`, and every fee back. -/
theorem pushAll_spec (xs ys : List (BitVec 32)) (hd : Option Ptr) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ (list I φ hd ys ⋆ vtR vtp fns.toList)) ⋆ plain)
      (pushAll ⟨ctx, vtp⟩ hd xs)
      (fun r => I.own ⋆ (built I φ (xs.reverse ++ ys) r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  pushAllWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) xs ys hd

/-- `build`, with a fee for each item of `xs`, returns the list of the items of `xs`, in order,
or `error.OutOfMemory` and the fees: on that path every node it allocated is given back. -/
theorem build_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (build ⟨ctx, vtp⟩ xs)
      (fun r => I.own ⋆ (built I φ xs r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  buildWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

/-- `buildThenFree` returns `ok` or `error.OutOfMemory`, and the caller owns what it owned
before: the allocator's state, the fees and the vtable. -/
theorem buildThenFree_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (buildThenFree ⟨ctx, vtp⟩ xs)
      (fun r => ⟪Ended r⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain)) :=
  buildThenFreeWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

end Client

/-! ## The properties of the client -/

/-- **`buildThenFree` never throws `.illegal`**, for every allocator that meets the contract. -/
theorem buildThenFree_noIllegal (xs : List (BitVec 32)) :
    NoIllegal xs.length (buildThenFree · xs) :=
  NoIllegal.of_spec fun ctx vtp fns I e φ hfit h => ⟨_, buildThenFree_spec ctx vtp fns I e φ hfit h xs⟩

/-- **`buildThenFree` leaks nothing**, on success and on every out-of-memory path. -/
theorem buildThenFree_noLeak (xs : List (BitVec 32)) :
    NoLeak xs.length (buildThenFree · xs) :=
  NoLeak.of_spec fun ctx vtp fns I e φ hfit h =>
    (buildThenFree_spec ctx vtp fns I e φ hfit h xs).post fun _ _ hr => (Zig.sep_lift.mp hr).2
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Client

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Client

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc (list)
open Lists.Alloc (fees)
open Lists.Client (pre builtOf Ended pushAllWith buildWith buildThenFreeWith pushAllWith_spec buildWith_spec
  buildThenFreeWith_spec)

-- BEGIN case instances
/-! ## The properties -/

/-- **No use after free, no double free, no invalid free**: for every environment, every
allocator that meets the contract, every memory that holds `pre … k` with any frame, and every
depth, the run of `c` never throws `.illegal`. -/
def NoIllegal (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run ≠ some (.error .illegal)

/-- **No leak**: under the premises of `NoIllegal`, a run that returns ends holding `pre … k`
again, with the same frame. -/
def NoLeak (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ∀ (v : α) (m' : Mem), ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run = some (.ok (v, m')) →
        ∃ r', Holds m' r' rF ∧ pre I φ vtp fns k r'

/-- A client with a `CTriple` from `pre … k`, for every allocator that meets the contract, never
throws `.illegal` (`FTriple.not_illegal`, for every triple). -/
theorem NoIllegal.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      ∃ Q, CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) Q) :
    NoIllegal k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs =>
  have ⟨_, t⟩ := hc ctx vtp fns I e φ hfit h
  (t.toSolo n).not_illegal hh hr hs

/-- A client with a `CTriple` from `pre … k` to `pre … k`, for every allocator that meets the
contract, leaks nothing (`FTriple.holds_of_ok`, for every triple). -/
theorem NoLeak.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) (fun _ => pre I φ vtp fns k)) :
    NoLeak k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs _ _ hrun =>
  have ⟨r', hh', hq, _⟩ := ((hc ctx vtp fns I e φ hfit h).toSolo n).holds_of_ok hh hr hs hrun
  ⟨r', hh', hq⟩

/-- What a build returns: the list of `xs`, or `error.OutOfMemory` and the fee of every item
back. -/
abbrev built (I : FAllocInv) (φ : Frac) (xs : List (BitVec 32)) :
    Except ErrName (Option Ptr) → FAssn :=
  builtOf (Alloc.node I φ) I φ xs

section Client
variable [Ext]

/-! ## The client -/

/-- Push the items of `xs` on `hd` with the generated `push`. If one fails, free the list built
so far with the generated `freeAll` and return the error (`pushAllWith`). -/
def pushAll (a : mem_Allocator) : Option Ptr → List (BitVec 32) →
    ConcM Tgt (Except ErrName (Option Ptr)) :=
  pushAllWith (push a) (freeAll a)

/-- Build the list of `xs`: push every item, then the generated `reverse` (`buildWith`). -/
def build (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName (Option Ptr)) :=
  buildWith (push a) (freeAll a) reverse xs

/-- Build the list of `xs`, then free it with the generated `freeAll` (`buildThenFreeWith`). -/
def buildThenFree (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName Unit) :=
  buildThenFreeWith (push a) (freeAll a) reverse xs

/-! ## Specifications -/

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
  (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
  (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I)

include hfit h

/-! The theorems of `push` and `freeAll` are applied in explicit mode, with `_` for the
environment, for the reason `Alloc.push_spec` applies `push_grant` so (the comment there). -/

/-- `pushAll` on a list of `ys`, with a fee for each item of `xs`, returns the list of `xs`
reversed in front of `ys`, or `error.OutOfMemory` with every node given back, including the ones
of `ys`, and every fee back. -/
theorem pushAll_spec (xs ys : List (BitVec 32)) (hd : Option Ptr) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ (list I φ hd ys ⋆ vtR vtp fns.toList)) ⋆ plain)
      (pushAll ⟨ctx, vtp⟩ hd xs)
      (fun r => I.own ⋆ (built I φ (xs.reverse ++ ys) r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  pushAllWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) xs ys hd

/-- `build`, with a fee for each item of `xs`, returns the list of the items of `xs`, in order,
or `error.OutOfMemory` and the fees: on that path every node it allocated is given back. -/
theorem build_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (build ⟨ctx, vtp⟩ xs)
      (fun r => I.own ⋆ (built I φ xs r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  buildWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

/-- `buildThenFree` returns `ok` or `error.OutOfMemory`, and the caller owns what it owned
before: the allocator's state, the fees and the vtable. -/
theorem buildThenFree_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (buildThenFree ⟨ctx, vtp⟩ xs)
      (fun r => ⟪Ended r⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain)) :=
  buildThenFreeWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

end Client

/-! ## The properties of the client -/

/-- **`buildThenFree` never throws `.illegal`**, for every allocator that meets the contract. -/
theorem buildThenFree_noIllegal (xs : List (BitVec 32)) :
    NoIllegal xs.length (buildThenFree · xs) :=
  NoIllegal.of_spec fun ctx vtp fns I e φ hfit h => ⟨_, buildThenFree_spec ctx vtp fns I e φ hfit h xs⟩

/-- **`buildThenFree` leaks nothing**, on success and on every out-of-memory path. -/
theorem buildThenFree_noLeak (xs : List (BitVec 32)) :
    NoLeak xs.length (buildThenFree · xs) :=
  NoLeak.of_spec fun ctx vtp fns I e φ hfit h =>
    (buildThenFree_spec ctx vtp fns I e φ hfit h xs).post fun _ _ hr => (Zig.sep_lift.mp hr).2
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Client

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Client

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc (list)
open Lists.Alloc (fees)
open Lists.Client (pre builtOf Ended pushAllWith buildWith buildThenFreeWith pushAllWith_spec buildWith_spec
  buildThenFreeWith_spec)

-- BEGIN case instances
/-! ## The properties -/

/-- **No use after free, no double free, no invalid free**: for every environment, every
allocator that meets the contract, every memory that holds `pre … k` with any frame, and every
depth, the run of `c` never throws `.illegal`. -/
def NoIllegal (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run ≠ some (.error .illegal)

/-- **No leak**: under the premises of `NoIllegal`, a run that returns ends holding `pre … k`
again, with the same frame. -/
def NoLeak (k : Nat) {α : Type} (c : ∀ [Ext], mem_Allocator → ConcM Tgt α) : Prop :=
  ∀ (_ : Ext) (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
    I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
    ∀ (n : Nat) (m : Mem) (r rF : Res), Holds m r rF → pre I φ vtp fns k r → m.FSeq →
      ∀ (v : α) (m' : Mem), ((Sched.soloRun n (c ⟨ctx, vtp⟩)).run m).run = some (.ok (v, m')) →
        ∃ r', Holds m' r' rF ∧ pre I φ vtp fns k r'

/-- A client with a `CTriple` from `pre … k`, for every allocator that meets the contract, never
throws `.illegal` (`FTriple.not_illegal`, for every triple). -/
theorem NoIllegal.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      ∃ Q, CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) Q) :
    NoIllegal k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs =>
  have ⟨_, t⟩ := hc ctx vtp fns I e φ hfit h
  (t.toSolo n).not_illegal hh hr hs

/-- A client with a `CTriple` from `pre … k` to `pre … k`, for every allocator that meets the
contract, leaks nothing (`FTriple.holds_of_ok`, for every triple). -/
theorem NoLeak.of_spec {k : Nat} {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hc : ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (Enc.size Node) (Enc.log2Align Node) → CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I →
      CTriple (pre I φ vtp fns k) (c ⟨ctx, vtp⟩) (fun _ => pre I φ vtp fns k)) :
    NoLeak k c := fun _ ctx vtp fns I e φ hfit h n _ _ _ hh hr hs _ _ hrun =>
  have ⟨r', hh', hq, _⟩ := ((hc ctx vtp fns I e φ hfit h).toSolo n).holds_of_ok hh hr hs hrun
  ⟨r', hh', hq⟩

/-- What a build returns: the list of `xs`, or `error.OutOfMemory` and the fee of every item
back. -/
abbrev built (I : FAllocInv) (φ : Frac) (xs : List (BitVec 32)) :
    Except ErrName (Option Ptr) → FAssn :=
  builtOf (Alloc.node I φ) I φ xs

section Client
variable [Ext]

/-! ## The client -/

/-- Push the items of `xs` on `hd` with the generated `push`. If one fails, free the list built
so far with the generated `freeAll` and return the error (`pushAllWith`). -/
def pushAll (a : mem_Allocator) : Option Ptr → List (BitVec 32) →
    ConcM Tgt (Except ErrName (Option Ptr)) :=
  pushAllWith (push a) (freeAll a)

/-- Build the list of `xs`: push every item, then the generated `reverse` (`buildWith`). -/
def build (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName (Option Ptr)) :=
  buildWith (push a) (freeAll a) reverse xs

/-- Build the list of `xs`, then free it with the generated `freeAll` (`buildThenFreeWith`). -/
def buildThenFree (a : mem_Allocator) (xs : List (BitVec 32)) : ConcM Tgt (Except ErrName Unit) :=
  buildThenFreeWith (push a) (freeAll a) reverse xs

/-! ## Specifications -/

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
  (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
  (h : CAllocSpec (CVTable.env (Alloc.env e) fns) ctx I)

include hfit h

/-! The theorems of `push` and `freeAll` are applied in explicit mode, with `_` for the
environment, for the reason `Alloc.push_spec` applies `push_grant` so (the comment there). -/

/-- `pushAll` on a list of `ys`, with a fee for each item of `xs`, returns the list of `xs`
reversed in front of `ys`, or `error.OutOfMemory` with every node given back, including the ones
of `ys`, and every fee back. -/
theorem pushAll_spec (xs ys : List (BitVec 32)) (hd : Option Ptr) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ (list I φ hd ys ⋆ vtR vtp fns.toList)) ⋆ plain)
      (pushAll ⟨ctx, vtp⟩ hd xs)
      (fun r => I.own ⋆ (built I φ (xs.reverse ++ ys) r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  pushAllWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) xs ys hd

/-- `build`, with a fee for each item of `xs`, returns the list of the items of `xs`, in order,
or `error.OutOfMemory` and the fees: on that path every node it allocated is given back. -/
theorem build_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (build ⟨ctx, vtp⟩ xs)
      (fun r => I.own ⋆ (built I φ xs r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  buildWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

/-- `buildThenFree` returns `ok` or `error.OutOfMemory`, and the caller owns what it owned
before: the allocator's state, the fees and the vtable. -/
theorem buildThenFree_spec (xs : List (BitVec 32)) :
    CTriple (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) (buildThenFree ⟨ctx, vtp⟩ xs)
      (fun r => ⟪Ended r⟫ ⋆ (I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain)) :=
  buildThenFreeWith_spec (@Alloc.push_spec _ ctx vtp fns I e φ · · hfit h)
    (@Alloc.freeAll_spec _ ctx vtp fns I e φ · · h) (Linked.reverse_thread · ·) xs

end Client

/-! ## The properties of the client -/

/-- **`buildThenFree` never throws `.illegal`**, for every allocator that meets the contract. -/
theorem buildThenFree_noIllegal (xs : List (BitVec 32)) :
    NoIllegal xs.length (buildThenFree · xs) :=
  NoIllegal.of_spec fun ctx vtp fns I e φ hfit h => ⟨_, buildThenFree_spec ctx vtp fns I e φ hfit h xs⟩

/-- **`buildThenFree` leaks nothing**, on success and on every out-of-memory path. -/
theorem buildThenFree_noLeak (xs : List (BitVec 32)) :
    NoLeak xs.length (buildThenFree · xs) :=
  NoLeak.of_spec fun ctx vtp fns I e φ hfit h =>
    (buildThenFree_spec ctx vtp fns I e φ hfit h xs).post fun _ _ hr => (Zig.sep_lift.mp hr).2
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Client
