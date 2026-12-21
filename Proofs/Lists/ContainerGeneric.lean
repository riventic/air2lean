import Proofs.Lists.Grants

/-!
# One sequence interface, once for every translation

`SeqImpl Tgt` is a reusable contract for a growable sequence of `u32` items, over a program's
target `Tgt`. A client sees an allocator type `A` with its value `alloc ctx vtp`, the environment's
allocator entries `env` (premise EXT-05; `docs/interfaces.md`), a handle type `H`, a
representation predicate `Rep I φ h xs` ("the container at `h` holds the abstract sequence `xs`,
in grants of the allocator with invariant `I` for the fee `φ`") and one operation, `add`, whose
contract `add_spec` mentions only the abstract sequence: `add` takes one fee `I.fee φ`
(`docs/sep-full-state.md` §The fee of a grant) and gives `xs ++ [v]`, or `error.OutOfMemory`,
the same `xs` and the fee back. The memory layout behind `Rep` is not part of the interface; a
container keeps the fee of each item it added. `add_spec` holds for every allocator whose
environment entries meet the allocator contract `CAllocSpec` (`Proofs/Lists/Alloc.lean`), with
the room `Room I xs` that the container's request needs of the contract (`FAllocInv.fits`).

The instances are the generated linked list and `std.ArrayListUnmanaged(u32)` of each
translation: the public one's (`Proofs/Lists/Container.lean`) and each Open interface case's
(`Proofs/Lists/ContainerCases.lean`). Clients that are parameterised by `S : SeqImpl Tgt`
(`tests/roadmap/container-contracts/Clients.lean`) are proved once and instantiate to every
instance unchanged. These are `CTriple`s (partial correctness, no panic, one thread), as the
allocator contract is. This module names no translation.
-/

namespace Lists.Container

open Zig Zig.Full Zig.Full.FAssn

/-- The abstract outcome of an `add` of `v` for the fee `fee` to the sequence `xs` held at `h`. -/
def Added {H : Type} (fee : FAssn) (Rep : H → List (BitVec 32) → FAssn) (h : H)
    (xs : List (BitVec 32)) (v : BitVec 32) : Except ErrName H → FAssn
  | .ok h' => Rep h' (xs ++ [v])
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ (fee ⋆ Rep h xs)

/-- A verified container of a sequence of `u32` items with an `add` at the end, for every
allocator that meets the allocator contract. -/
structure SeqImpl (Tgt : Type) where
  /-- `std.mem.Allocator` and its value `⟨ctx, vtable⟩`. -/
  A : Type
  alloc : Ptr → Ptr → A
  /-- The environment's allocator entries (premise EXT-05) from the program's `Ext`. -/
  env : AllocEnv Tgt → AllocEnv Tgt
  /-- The handle a client keeps. -/
  H : Type
  /-- The container at `h` holds the abstract sequence `xs`, in grants of `I`'s allocator for
  the fee `φ`. -/
  Rep : FAllocInv → Frac → H → List (BitVec 32) → FAssn
  /-- What an add to `xs` needs of the allocator's contract (`FAllocInv.fits`). -/
  Room : FAllocInv → List (BitVec 32) → Prop
  /-- Add an item at the end; on success the (possibly new) handle. -/
  add : A → H → BitVec 32 → ConcM Tgt (Except ErrName H)
  /-- For one fee, the representation is preserved and the sequence grows by `v`, or nothing
  changes and the fee comes back, for every allocator that meets the contract. An add may push
  stack locals, so it runs in the plain mode (`plain`). -/
  add_spec : ∀ (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
    (h : H) (xs : List (BitVec 32)) (v : BitVec 32), Room I xs →
    CAllocSpec (CVTable.env (env e) fns) ctx I →
    CTriple (I.own ⋆ (I.fee φ ⋆ (Rep I φ h xs ⋆ vtR vtp fns.toList)) ⋆ plain) (add (alloc ctx vtp) h v)
      (fun r => I.own ⋆ (Added (I.fee φ) (Rep I φ) h xs v r ⋆ vtR vtp fns.toList) ⋆ plain)

end Lists.Container
