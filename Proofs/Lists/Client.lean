import Proofs.Lists.Alloc
import Proofs.Lists.ClientGeneric
import ZigLean.Sep.Core.Witness

/-!
# A client of the generated list functions, for every allocator

A Lean client composes three functions translated from `examples/lists/lists.zig`
(`Proofs/Lists/Open.lean`): `push` once per item, `reverse`, then `freeAll`. If a `push` fails
with `error.OutOfMemory`, the client frees the part of the list it has built, as a Zig
`errdefer freeAll(a, head)` would. `buildThenFree` is the Lean form of

    fn buildThenFree(a: Allocator, xs: []const u32) !void {
        var head: ?*Node = null;
        for (xs) |x| head = push(a, head, x) catch |e| { freeAll(a, head); return e; };
        head = reverse(head);
        freeAll(a, head);
    }

The allocator `a` is a parameter: every call through it reaches the environment (`Ext`,
premise EXT-05), and the theorems assume only the `std.mem.Allocator` contract `CAllocSpec` of
that allocator (`Proofs/Lists/Alloc.lean`, `docs/interfaces.md`). The client starts with one fee
per item (`fees I φ xs.length`); every free gives a fee back. The client and its specifications
are stated once over any `push`, `freeAll` and `reverse` (`Proofs/Lists/ClientGeneric.lean`) and
are here over the translation's, from their theorems.

`NoIllegal k c` and `NoLeak k c` are the memory-safety properties of a client `c` of one
allocator that starts with `k` fees (`pre`), for every environment, every allocator that meets the
contract, every memory that holds `pre` with any frame and every depth of the run: the run never
throws `.illegal` (no use after free, double free or invalid free), and a run that returns ends
holding `pre` again with the same frame (no leak). `NoIllegal.of_spec` and `NoLeak.of_spec` derive
them from a `CTriple` of the client; `buildThenFree_noIllegal` and `buildThenFree_noLeak` are the
instances for `buildThenFree`. `tutorials/memory-safety/Main.lean` walks through them, and
`tests/roadmap/alloc-translated/ListsPage.lean` refutes them for wrong clients.

Each Open interface case that claims the allocator proofs has these definitions and theorems over
its own translation (`Proofs/Lists/ClientCases.lean`: the block below, copied by
`scripts/gen-integrity.py write-instances`).
-/

namespace Lists.Client

open Zig Zig.FAssn Lists.Open Lists.Alloc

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

end Lists.Client
