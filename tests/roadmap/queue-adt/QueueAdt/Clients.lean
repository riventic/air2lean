import QueueAdt.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Queue
import ZigLean.Sep.Full.Cost

/-!
# Clients of the queue contract, proved from the contract only (P04, P06)

`rotate`, `rotateShift` and `pushAll` are generated from `queue.zig`; their bodies call the
generated operations of `Ring` or `Shift`. Each theorem here is stated for **every** contract
over the operations its body calls (`S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop
Ring_count`, `ZigLean/Sep/Full/Queue.lean`): the proof has `S.Rep` as an opaque assertion and
`S.push_spec`, `S.pop_spec` as its only rules about the operations, so no proof here unfolds a
representation or an operation's body, and none imports an implementation's proof.
`QueueAdt/Instances.lean` instantiates them to the ring and to the shifting array.

* `rotate_spec`, `rotateShift_spec`: a rotation moves the front item to the back, and returns,
  in exactly the declared steps of its `pop` and its `push` (`rotateSteps`). Its `push` cannot
  fail (the `catch unreachable` is not reached): the `pop` left room.
* `pushAll` (P06) with its step count, for every implementation and on every outcome, is in
  `QueueAdt/Bounds.lean`; `pushed_take_upd` below is its repetition's update.

The counts are steps of the model (loop-body runs, SEM-05), not CPU time.
-/

namespace QueueAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-! ## Client 1: `rotate` (on every implementation) -/

section Rotate

variable {H α : Type} {push : H → α → MemM (Except ErrName Unit)} {pop : H → MemM (Option α)}
  {len : H → MemM (BitVec 64)} (S : QueueImpl H α push pop len)

/-- The queue after a rotation: the front item is at the back. -/
def Rotated (h : H) (C : Nat) : List α → FAssn
  | [] => S.Rep h C []
  | x :: xs => S.Rep h C (xs ++ [x])

/-- The steps of the `push` of a rotation: none for the empty queue, else the declared count of
the `push` of the front item to the rest. -/
def rotPushSteps (C : Nat) : List α → Nat
  | [] => 0
  | x :: xs => S.pushSteps C xs x

/-- The steps of a rotation, by the declared counts: the `pop`, then the `push`. -/
def rotateSteps (C : Nat) (xs : List α) : Nat :=
  S.popSteps C xs + rotPushSteps S C xs

/-- The stack need of the `push` of a rotation, by the declared need. -/
def rotPushRoom (C : Nat) : List α → Nat
  | [] => 0
  | x :: xs => S.pushRoom C xs x

/-- The stack need of a rotation, by the declared needs: the `pop` gives its room back before
the `push`. -/
def rotateRoom (C : Nat) (xs : List α) : Nat :=
  Max.max (S.popRoom C xs) (rotPushRoom S C xs)

end Rotate

variable (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count)
  (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat)

/-- **`rotate`** moves the front item to the back, for every queue implementation over the
generated operations, in exactly the steps of its `pop` and its `push` (`rotateSteps`), with the
room on the stack that they need (`rotateRoom`): partially correct in both stack modes, totally
under a budget. Its `push` cannot fail: the `pop` left room. The `pop` and the `push` take their
credits from the `rotateSteps` held, and their receipts are that sum (`fsym`'s sum laws). -/
theorem rotate_spec (q : Ptr) (C : Nat) (xs : List (BitVec 32)) (hk : rotateRoom S C xs ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (rotateSteps S C xs)) (rotate q)
      (fun _ => (Rotated S q C xs ⋆ room κ k) ⋆ spent (rotateSteps S C xs)) := by
  unfold rotateRoom at hk
  unfold rotate rotateSteps
  fsym [S.push_spec, S.pop_spec]

/-- **`rotateShift`**, the same program over the operations of `Shift`, for every queue
implementation over them. -/
theorem rotateShift_spec (S : QueueImpl Ptr (BitVec 16) Shift_push Shift_pop Shift_count)
    (q : Ptr) (C : Nat) (xs : List (BitVec 16)) (hk : rotateRoom S C xs ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (rotateSteps S C xs)) (rotateShift q)
      (fun _ => (Rotated S q C xs ⋆ room κ k) ⋆ spent (rotateSteps S C xs)) := by
  unfold rotateRoom at hk
  unfold rotateShift rotateSteps
  fsym [S.push_spec, S.pop_spec]

/-- **`rotateSpill`**, the same program over the operations of `Spill`, for every queue
implementation over them. -/
theorem rotateSpill_spec (S : QueueImpl Ptr (BitVec 32) Spill_push Spill_pop Ring_count)
    (q : Ptr) (C : Nat) (xs : List (BitVec 32)) (hk : rotateRoom S C xs ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (rotateSteps S C xs)) (rotateSpill q)
      (fun _ => (Rotated S q C xs ⋆ room κ k) ⋆ spent (rotateSteps S C xs)) := by
  unfold rotateRoom at hk
  unfold rotateSpill rotateSteps
  fsym [S.push_spec, S.pop_spec]

/-! ## Client 2: `pushAll` (its step count: `QueueAdt/Bounds.lean`) -/

variable (q : Ptr) (C : Nat) (xs ys : List (BitVec 32))

/-- A repetition's update: the pushed item `ys[k]` extends the pushed prefix of `ys`. -/
theorem pushed_take_upd {k k' : Nat} (hk : k < ys.length) (hk' : k' = k + 1) :
    EUpd (S.Rep q C (xs ++ ys.take k ++ [ys[k]])) (S.Rep q C (xs ++ ys.take k')) :=
  EUpd.of_imp fun _ h => by
    have e : xs ++ ys.take k ++ [ys[k]] = xs ++ ys.take k' := by
      subst hk'
      rw [List.append_assoc, List.take_append_getElem hk]
    rw [← e]
    exact h

end QueueAdt
