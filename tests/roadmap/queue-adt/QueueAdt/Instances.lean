import QueueAdt.Ring
import QueueAdt.Shift
import QueueAdt.Spill
import QueueAdt.Clients
import QueueAdt.Bounds

/-!
# The clients on the ring buffer, on the shifting array and through a stack block (P04, P06)

The client theorems of `QueueAdt/Clients.lean`, each proved once for every queue contract over
the generated operations, at the instances `ringQueue` (`QueueAdt/Ring.lean`), `shiftQueue`
(`QueueAdt/Shift.lean`) and `spillQueue ringQueue` (`QueueAdt/Spill.lean`): the statements about
the generated program with its own representation predicate. Nothing is proved again here; the step
counts and the stack needs are the declared ones (`rotateSteps`, `rotateRoom`).

The ring and the shifting array declare the stack need 0, so their statements name no stack
resource. `Spill` declares the 8 bytes of its block: `spill_rotate_budget` runs under a budget with
that room, `spill_rotate_plain` in the plain mode, both from the one client theorem.
-/

namespace QueueAdt
open Zig Zig.Full Zig.Full.FAssn

/-- `rotate` on the ring buffer moves the front item to the back. -/
theorem ring_rotate (q : Ptr) (C : Nat) (xs : List (BitVec 32)) :
    FTotalTriple (ring q C xs) (rotate q) (fun _ => Rotated ringQueue q C xs) := by
  have hs := FTotalTriple.of_room_zero (rotate_spec ringQueue .total (.budget 0 0 0) 0 q C xs
    (by cases xs <;> exact Nat.le_refl 0))
  rw [show rotateSteps ringQueue C xs = 0 by cases xs <;> rfl] at hs
  exact FTotalTriple.credits_zero_iff.mp hs

/-- **`pushAll` on the ring buffer, under the capacity premise** `xs.length + ys.length ≤ C`:
every item is pushed, for `ys.length + 1` credits and as many receipts. -/
theorem ring_pushAll_exact (q : Ptr) (C : Nat) (xs ys : List (BitVec 32)) (vs : Slice)
    (hlen : vs.len.toNat = ys.length) (hroom : xs.length + ys.length ≤ C) :
    FTotalTriple ((ring q C xs ⋆ up (arr vs.ptr ys)) ⋆ credits (ys.length + 1)) (pushAll q vs)
      (fun r => (⟪r = vs.len⟫ ⋆ (ring q C (xs ++ ys) ⋆ up (arr vs.ptr ys))) ⋆
        spent (ys.length + 1)) :=
  pushAll_exact_free ringQueue q C xs ys vs
    (pushesSteps_free ringQueue (fun _ _ _ => rfl) C xs ys)
    (pushAllRoom_free ringQueue (fun _ _ _ => rfl) C xs ys) hlen hroom

/-- `pushAll` on the ring buffer cannot be paid with `ys.length` credits. -/
theorem ring_pushAll_not_within (q : Ptr) (C : Nat) (xs ys : List (BitVec 32)) (vs : Slice)
    (hlen : vs.len.toNat = ys.length) (hroom : xs.length + ys.length ≤ C) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hl : (ring q C xs ⋆ up (arr vs.ptr ys)) r) (hseq : m.FSeq)
    (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple ((ring q C xs ⋆ up (arr vs.ptr ys)) ⋆ credits ys.length) (pushAll q vs) Q :=
  pushAll_not_within_free ringQueue q C xs ys vs
    (pushesSteps_free ringQueue (fun _ _ _ => rfl) C xs ys)
    (pushAllRoom_free ringQueue (fun _ _ _ => rfl) C xs ys) hlen hroom hh hl hseq hc Q

/-- **`pushAll` on the ring buffer, on every outcome** (`pushAll_spec`, `QueueAdt/Bounds.lean`):
it pushes the first `min ys.length (C - xs.length)` items in exactly one step more than it
pushes. -/
theorem ring_pushAll_spec (q : Ptr) (C : Nat) (xs ys : List (BitVec 32)) (vs : Slice)
    (hlen : vs.len.toNat = ys.length) :
    FTotalTriple ((ring q C xs ⋆ up (arr vs.ptr ys)) ⋆
        credits (min ys.length (C - xs.length) + 1)) (pushAll q vs)
      (fun r => (⟪r.toNat = min ys.length (C - xs.length)⟫ ⋆
        (ring q C (xs ++ ys.take (min ys.length (C - xs.length))) ⋆ up (arr vs.ptr ys))) ⋆
          spent (min ys.length (C - xs.length) + 1)) := by
  have h : FTotalTriple _ _ _ := pushAll_spec ringQueue q C xs ys vs .total (.budget 0 0 0) 0 hlen
    (Nat.le_of_eq (pushAllRoom_free ringQueue (fun _ _ _ => rfl) C xs ys))
  simp only [pushAllSteps_free ringQueue (fun _ _ _ => rfl), room_zero, Full.sep_emp_eq] at h
  exact h

/-- A rotation of the shifting array runs one step per item: the moves of its `pop`. -/
theorem shift_rotateSteps (C : Nat) (xs : List (BitVec 16)) :
    rotateSteps shiftQueue C xs = xs.length := by
  cases xs <;> rfl

/-- **`rotateShift` on the shifting array** moves the front item to the back in exactly
`xs.length` steps. -/
theorem shift_rotate (q : Ptr) (C : Nat) (xs : List (BitVec 16)) :
    FTotalTriple (shift q C xs ⋆ credits xs.length) (rotateShift q)
      (fun _ => Rotated shiftQueue q C xs ⋆ spent xs.length) := by
  have hs := FTotalTriple.of_room_zero (rotateShift_spec .total (.budget 0 0 0) 0 shiftQueue q C xs
    (by cases xs <;> exact Nat.le_refl 0))
  rw [shift_rotateSteps] at hs
  exact hs

/-- A rotation through `Spill` over the ring needs the 8 bytes of one block: the `pop` gives its
block back before the `push`. -/
theorem spill_rotateRoom (C : Nat) (xs : List (BitVec 32)) :
    rotateRoom (spillQueue ringQueue) C xs = 8 := by
  cases xs <;> rfl

theorem spill_rotateSteps (C : Nat) (xs : List (BitVec 32)) :
    rotateSteps (spillQueue ringQueue) C xs = 0 := by
  cases xs <;> rfl

/-- **`rotateSpill` under a budget**: with 8 bytes left on the thread's stack a rotation returns
(total correctness) and gives them back. -/
theorem spill_rotate_budget (q : Ptr) (C : Nat) (xs : List (BitVec 32)) (t : ThreadId) (B D : Nat)
    (h : D + 8 ≤ B) :
    FTotalTriple (ring q C xs ⋆ (cur t ⋆ sp t B D)) (rotateSpill q)
      (fun _ => Rotated ringQueue q C xs ⋆ (cur t ⋆ sp t B D)) := by
  have hs := rotateSpill_spec .total (.budget t B D) 8 (spillQueue ringQueue) q C xs
    (Nat.le_of_eq (spill_rotateRoom C xs))
  rw [spill_rotateSteps] at hs
  exact FLogic.of_room (κ := .budget t B D) (L := .total) h (FTotalTriple.credits_zero_iff.mp hs)

/-- **`rotateSpill` in the plain mode**, from the same client theorem: partial correctness, for the
address space can be full (STK-01). -/
theorem spill_rotate_plain (q : Ptr) (C : Nat) (xs : List (BitVec 32)) :
    FTriple (ring q C xs ⋆ plain) (rotateSpill q)
      (fun _ => Rotated ringQueue q C xs ⋆ plain) := by
  have hs := rotateSpill_spec .partial .noBudget 8 (spillQueue ringQueue) q C xs
    (Nat.le_of_eq (spill_rotateRoom C xs))
  rw [spill_rotateSteps] at hs
  simp only [credits_zero, spent_zero, Full.sep_emp_eq] at hs
  exact FTriple.of_room_plain hs

end QueueAdt
