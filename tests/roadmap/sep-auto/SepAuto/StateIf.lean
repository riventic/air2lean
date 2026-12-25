import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Iface.AllocHolding
import ZigLean.Sep.Inv.NodeBump

/-!
# An `if` of the state, split at a return

A state can hold an assertion-level `if` whose branches bind values and name their parts by
definitions: the refined `resize` (`FAllocInv.rresizePost`) hands over the new bytes of a growth as
`if len < n then ∃ t, … ⋆ pclaim p …`. A return takes the branch that the facts decide, else splits
(`closeEntail`), and unfolds that branch also under its existentials, as the walk unfolds its state: the
claim of a pointer is the claim of the pointer's block, whichever of the two the postcondition states.
-/

namespace SepAuto.StateIf

open Zig Zig.FAssn

/-- What a growth hands over: some bytes and the pointer's claim on them, under an `if` and an `∃`. -/
def grown (p q : Ptr) (lo hi : Nat) (t : STag) : FAssn :=
  if lo < hi then FAssn.ex fun v : BitVec 64 => ⟪v.toNat < hi⟫ ⋆ (up (pts q 8 v) ⋆ pclaim p lo hi t) else emp

/-- `grown` without the claim. -/
def unclaimed (q : Ptr) (lo hi : Nat) : FAssn :=
  if lo < hi then FAssn.ex fun v : BitVec 64 => ⟪v.toNat < hi⟫ ⋆ up (pts q 8 v) else emp

/-- `grown` with a second `∃`. -/
def grown2 (p q : Ptr) (lo hi : Nat) (t : STag) : FAssn :=
  if lo < hi then FAssn.ex fun v : BitVec 64 => FAssn.ex fun w : BitVec 64 =>
    up (pts q 8 (v + w)) ⋆ pclaim p lo hi t else emp

/-- **The refined `resize` of an allocator that holds more**: the child's result, unread, is the result
of the allocator over it (the ledger's reproducer). -/
theorem resize_holding (CI : ChildAlloc) (M : FAssn) (p : Ptr) (k len n A S : Nat) (K : BlockKind)
    (q q' φ : Frac) (tl : Array Byte) :
    FTotalTriple (CI.rresizePost p k len n A S K q q' φ tl true ⋆ M) (pure ())
      (fun _ => (CI.holding M).rresizePost p k len n A S K q q' φ tl true) := by
  fsym

/-- Likewise for a failure: a shrink returns the released bytes' claim. -/
theorem resize_holding_fail (CI : ChildAlloc) (M : FAssn) (p : Ptr) (k len n A S : Nat) (K : BlockKind)
    (q q' φ : Frac) (tl : Array Byte) :
    FTotalTriple (CI.rresizePost p k len n A S K q q' φ tl false ⋆ M) (pure ())
      (fun _ => (CI.holding M).rresizePost p k len n A S K q q' φ tl false) := by
  fsym

/-- The branch is taken by a fact: the postcondition names the block. -/
theorem decided (p q : Ptr) (b : BlockId) (lo hi : Nat) (t : STag) (hp : p.block = some b) (h : lo < hi) :
    FTotalTriple (grown p q lo hi t) (pure ())
      (fun _ => FAssn.ex fun v : BitVec 64 => up (pts q 8 v) ⋆ bclaim b lo hi t) := by
  fsym

/-- The branch is split: the postcondition has the same definition. -/
theorem split (p q : Ptr) (lo hi : Nat) (t : STag) :
    FTotalTriple (grown p q lo hi t) (pure ()) (fun _ => grown p q lo hi t) := by
  fsym

/-- Two existentials over the claim. -/
theorem split_two (p q : Ptr) (lo hi : Nat) (t : STag) :
    FTotalTriple (grown2 p q lo hi t) (pure ()) (fun _ => grown2 p q lo hi t) := by
  fsym

/-- An `if` in the branch's existential. -/
theorem nested (p q : Ptr) (lo hi n : Nat) (t : STag) :
    FTotalTriple (FAssn.ex fun m : Nat => if n < m then grown p q lo hi t else emp) (pure ())
      (fun _ => FAssn.ex fun m : Nat => if n < m then grown p q lo hi t else emp) := by
  fsym

/-- A branch that the planner does not close is left as it stands: a fact of the caller closes it. -/
theorem left_open (p : Ptr) (lo hi : Nat) (t : STag)
    (grow : ∀ b, p.block = some b → EUpd (bclaim b lo hi t) (bclaim b lo (hi + 1) t)) :
    FTotalTriple (if lo < hi then pclaim p lo hi t else emp) (pure ())
      (fun _ => if lo < hi then pclaim p lo (hi + 1) t else emp) := by
  fsym
  exact (grow _ ‹_›).trans (by fsym_entail)

/-! ## Rejected: `split` with one thing changed -/

set_option linter.unusedVariables false

/-- Another range of the block. -/
example (p q : Ptr) (lo hi : Nat) (t : STag) : True := by
  fail_if_success
    have : FTotalTriple (grown p q lo hi t) (pure ())
        (fun _ => if lo < hi then FAssn.ex fun v : BitVec 64 => up (pts q 8 v) ⋆ pclaim p lo (hi + 1) t else emp) := by
      fsym
  trivial

/-- Another pointer's claim. -/
example (p p' q : Ptr) (lo hi : Nat) (t : STag) : True := by
  fail_if_success
    have : FTotalTriple (grown p q lo hi t) (pure ()) (fun _ => grown p' q lo hi t) := by fsym
  trivial

/-- A claim in another world. -/
example (p q : Ptr) (lo hi γ e : Nat) : True := by
  fail_if_success
    have : FTotalTriple (grown p q lo hi none) (pure ()) (fun _ => grown p q lo hi (some (γ, e))) := by fsym
  trivial

/-- No claim in the state. -/
example (p q : Ptr) (lo hi : Nat) (t : STag) : True := by
  fail_if_success
    have : FTotalTriple (unclaimed q lo hi) (pure ()) (fun _ => grown p q lo hi t) := by fsym
  trivial

/-- The branch that the facts exclude. -/
example (p q : Ptr) (lo hi : Nat) (t : STag) (h : hi ≤ lo) : True := by
  fail_if_success
    have : FTotalTriple (grown p q lo hi t) (pure ()) (fun _ => pclaim p lo hi t) := by fsym
  trivial

end SepAuto.StateIf
