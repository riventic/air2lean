import ZigLean.Sep.Fsym.AutoAll

/-!
# `fsym` regressions: a slice offered in parts and a state that only a relation names

The offer family of the invariant generator (docs/invariant-synthesis.md) needs three things of the
planner: a view that gives the wanted atom goes before one that only has its head, an unknown family
`?P k ?s` next to a frame is one atom of the state, and a pure lemma fixes an unknown that only the
fact it proves names.
-/

namespace SepAuto.Offer

open Zig Zig.FAssn

/-- The whole array of an `offered` slice, though the context bounds an index that a cut could use. -/
theorem whole_before_parts (q : Ptr) (i : BitVec 64) (xs : List (BitVec 32)) (_h : i.toNat ≤ xs.length) :
    FTotalTriple (offered (fun q (ys : List (BitVec 32)) => up (arr q ys)) 4 q xs) (pure ())
      (fun _ => up (arr q xs)) := by fsym

/-- The part from `i` on, for a rule that wants it, and the whole again. -/
theorem rest (q : Ptr) (i : BitVec 64) (xs : List (BitVec 32)) (h : i.toNat ≤ xs.length) (c : MemM Unit)
    (hc : ∀ ys : List (BitVec 32), FTotalTriple (up (arr (q.elem 4 i) ys)) c (fun _ => up (arr (q.elem 4 i) ys))) :
    FTotalTriple (offered (fun q (ys : List (BitVec 32)) => up (arr q ys)) 4 q xs) c
      (fun _ => offered (fun q (ys : List (BitVec 32)) => up (arr q ys)) 4 q xs) := by fsym [hc]

/-- The rule's family `?P` is `Open`, its frame `?R` is `Own`, and its first state `?l`, which only the
relation names, is the state now (`StreamWrote.start`). -/
theorem entry_state (Own : FAssn) (Open : Nat → FileLog → FAssn) (l : FileLog) (xs : List UInt8)
    (c : MemM Unit)
    (hc : ∀ (P : Nat → FileLog → FAssn) (R : FAssn) (l : FileLog),
      FTotalTriple (FAssn.ex fun l' : FileLog => ⟪StreamWrote #[] l l' xs (.ok 0)⟫ ⋆ R ⋆ P 3 l') c
        (fun _ => R ⋆ P 3 l)) :
    FTotalTriple (Own ⋆ Open 3 l) c (fun _ => Own ⋆ Open 3 l) := by fsym [hc]

/-- Not from the state of another object: `?P 3 ?l'` is not `Open 4 l`. -/
theorem other_object_rejected (Own : FAssn) (Open : Nat → FileLog → FAssn) (l : FileLog) (xs : List UInt8)
    (c : MemM Unit)
    (hc : ∀ (P : Nat → FileLog → FAssn) (R : FAssn) (l : FileLog),
      FTotalTriple (FAssn.ex fun l' : FileLog => ⟪StreamWrote #[] l l' xs (.ok 0)⟫ ⋆ R ⋆ P 3 l') c
        (fun _ => R ⋆ P 3 l))
    (h : FTotalTriple (Own ⋆ Open 4 l) c (fun _ => Own ⋆ Open 4 l)) :
    FTotalTriple (Own ⋆ Open 4 l) c (fun _ => Own ⋆ Open 4 l) := by
  fail_if_success (fsym [hc]; done)
  exact h

/-- Not where no lemma proves the relation: one byte accepted changes the log. -/
theorem unproved_relation_rejected (Own : FAssn) (Open : Nat → FileLog → FAssn) (l : FileLog) (xs : List UInt8)
    (c : MemM Unit)
    (hc : ∀ (P : Nat → FileLog → FAssn) (R : FAssn) (l : FileLog),
      FTotalTriple (FAssn.ex fun l' : FileLog => ⟪StreamWrote #[] l l' xs (.ok 1)⟫ ⋆ R ⋆ P 3 l') c
        (fun _ => R ⋆ P 3 l))
    (h : FTotalTriple (Own ⋆ Open 3 l) c (fun _ => Own ⋆ Open 3 l)) :
    FTotalTriple (Own ⋆ Open 3 l) c (fun _ => Own ⋆ Open 3 l) := by
  fail_if_success (fsym [hc]; done)
  exact h

/-- A value stored over a loop's stack slot is its `pts` for the call that reads it, and the slot again at
the end of the iteration. -/
theorem store_in_slot (q : Ptr) (s : Slice) (R : FAssn) (c : MemM Unit)
    (hc : FTotalTriple (up (pts q 8 s)) c (fun _ => up (pts q 8 s))) :
    FTotalTriple (slotAt q 8 16 ⋆ R) (do let _ ← Zig.store (α := Slice) 8 q s; c) (fun _ => R ⋆ slotAt q 8 16) := by
  fsym [hc]

/-- The same next to the authority of the slot's block, which the zero-size store's rule takes: that rule's
size condition is refuted for a slice, so the slot's view goes first. -/
theorem store_in_slot_of_block (q : Ptr) (b : BlockId) (A : Nat) (s : Slice) (hb : q.block = some b)
    (h0 : q.off = 0) (hA : A % 8 = 0) :
    CTriple (slotAt q 8 16 ⋆ bauth b 16 .stack Frac.one ⋆ known b A)
      (ConcM.liftMem (Tgt := Unit) (Zig.store (α := Slice) 8 q s))
      (fun _ => bauth b 16 .stack Frac.one ⋆ known b A ⋆ up (pts q 8 s)) := by fsym

/-- A slot has no value before the store: a call that reads one is not reached. -/
theorem unwritten_slot_rejected (q : Ptr) (s : Slice) (c : MemM Unit)
    (hc : FTotalTriple (up (pts q 8 s)) c (fun _ => up (pts q 8 s)))
    (h : FTotalTriple (slotAt q 8 16) c (fun _ => slotAt q 8 16)) :
    FTotalTriple (slotAt q 8 16) c (fun _ => slotAt q 8 16) := by
  fail_if_success (fsym [hc]; done)
  exact h

end SepAuto.Offer
