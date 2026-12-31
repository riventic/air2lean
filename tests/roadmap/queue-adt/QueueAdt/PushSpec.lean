import QueueAdt.Clients

/-!
# What `pushAll` promises, and the laws of its counts (P06, P09)

The input of `air2lean-invgen` for the loop of `pushAll` (`QueueAdt/PushInv.lean`, `--contract`): the statement of the
function (`PushAllStmt`), the contract of the `push` that the loop calls (`ring_push`) and the update that adds a
pushed item to the first items (`pushed_take`). `QueueAdt/Bounds.lean` proves the statement by the generated invariant.

* `pushAllSteps S C xs ys`: the steps of `pushAll` of `ys` onto the queue `xs` of capacity `C`.
  Each item costs one run of the loop's body and the declared count of its `push`
  (`S.pushSteps`); the loop ends after the final test, or at the first `push` that fails (a full
  queue): that push is paid, and nothing after it runs.
* `pushAllRoom S C xs ys`: the stack need, the largest declared need of a `push` that runs
  (`S.pushRoom`): each push gives its room back before the next.
* `ranSteps S C xs ys`: the declared counts of the pushes that run. The laws of the counts are about it
  (`@[fsym_arith]`): a run of the body for each item that is pushed and one more (`pushAllSteps_eq`), and one item
  more (`ranSteps_at`).
-/

namespace QueueAdt
open Zig Zig.FAssn Zig.Auto

section Steps

variable {H α : Type} {push : H → α → MemM (Except ErrName Unit)} {pop : H → MemM (Option α)}
  {len : H → MemM (BitVec 64)} (S : QueueImpl H α push pop len)

/-- The steps of `pushAll` of `ys` onto the queue `xs` of capacity `C`: per item one run of the
loop's body and the declared count of its `push`; after a `push` that fails (a full queue) the
loop ends, after the last item it runs its final test. -/
def pushAllSteps (C : Nat) : List α → List α → Nat
  | _, [] => 1
  | xs, y :: ys => 1 + S.pushSteps C xs y + if xs.length < C then pushAllSteps C (xs ++ [y]) ys else 0

/-- The declared counts of the pushes that `pushAll` runs: up to the first that fails. -/
def ranSteps (C : Nat) : List α → List α → Nat
  | _, [] => 0
  | xs, y :: ys => S.pushSteps C xs y + if xs.length < C then ranSteps C (xs ++ [y]) ys else 0

/-- A run of the body for each item that is pushed, one more (the push that fails, or the final test), and the
declared counts of the pushes. -/
@[fsym_arith] theorem pushAllSteps_eq (C : Nat) :
    ∀ (xs ys : List α), pushAllSteps S C xs ys = min ys.length (C - xs.length) + 1 + ranSteps S C xs ys
  | _, [] => by simp [pushAllSteps, ranSteps]
  | xs, y :: ys => by
    rw [pushAllSteps, ranSteps, List.length_cons]
    split
    · rw [pushAllSteps_eq C (xs ++ [y]) ys, List.length_append, List.length_singleton]
      omega
    · omega

/-- The pushes from the item `ys[i]` on: its own, and the ones after it if it had room. -/
@[fsym_arith] theorem ranSteps_at {C i : Nat} {xs ys : List α} (hi : i < ys.length) :
    ranSteps S C (xs ++ ys.take i) (ys.drop i) = S.pushSteps C (xs ++ ys.take i) ys[i] +
      if xs.length + i < C then ranSteps S C (xs ++ ys.take (i + 1)) (ys.drop (i + 1)) else 0 := by
  rw [List.drop_eq_getElem_cons hi, ranSteps, List.append_assoc, List.take_append_getElem hi]
  simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

/-- No item is left. -/
@[fsym_arith] theorem ranSteps_end {C i : Nat} {xs ys : List α} (hi : ys.length ≤ i) :
    ranSteps S C (xs ++ ys.take i) (ys.drop i) = 0 := by
  rw [List.drop_eq_nil_of_le hi, ranSteps]

attribute [fsym_arith] List.length_take List.length_drop List.length_append List.take_zero List.drop_zero List.append_nil

/-- The stack need of `pushAll` of `ys` onto the queue `xs` of capacity `C`: the largest declared
need of a `push` that it runs. A push gives its room back, so the needs do not add up. -/
def pushAllRoom (C : Nat) : List α → List α → Nat
  | _, [] => 0
  | xs, y :: ys =>
    Max.max (S.pushRoom C xs y) (if xs.length < C then pushAllRoom C (xs ++ [y]) ys else 0)

/-- The need covers every push that `pushAll` runs. -/
theorem pushRoom_le (C : Nat) :
    ∀ (xs ys : List α) (j : Nat) (hj : j < ys.length), (j = 0 ∨ xs.length + j ≤ C) →
      S.pushRoom C (xs ++ ys.take j) ys[j] ≤ pushAllRoom S C xs ys
  | xs, y :: ys, 0, _, _ => by
    simpa only [List.take_zero, List.append_nil, List.getElem_cons_zero, pushAllRoom] using
      Nat.le_max_left ..
  | xs, y :: ys, j + 1, hj, h => by
    have ih := pushRoom_le C (xs ++ [y]) ys j (by simpa using hj)
      (.inr (by simp only [List.length_append, List.length_singleton]; omega))
    simp only [List.take_succ_cons, List.getElem_cons_succ, pushAllRoom]
    rw [ite_eq_left (by omega)]
    simp only [List.append_assoc, List.singleton_append] at ih
    exact Nat.le_trans ih (Nat.le_max_right ..)

/-- Room for `pushAll` is room for its push of `ys[i]`. -/
@[fsym] theorem pushRoom_fits {C i k : Nat} {xs ys : List α} (hk : pushAllRoom S C xs ys ≤ k) (hi : i < ys.length)
    (hc : i ≤ C - xs.length) : S.pushRoom C (xs ++ ys.take i) ys[i] ≤ k :=
  Nat.le_trans (pushRoom_le S C xs ys i hi (by omega)) hk

end Steps

/-- The contract of the `push` that `pushAll`'s loop calls: the one of the queue implementation. -/
theorem ring_push (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count) (L : FLogic) (κ : StackPos)
    [L.Pushes κ] (k : Nat) (q : Ptr) (C : Nat) (xs : List (BitVec 32)) (v : BitVec 32) (hk : S.pushRoom C xs v ≤ k) :
    L.T ((S.Rep q C xs ⋆ room κ k) ⋆ credits (S.pushSteps C xs v)) (Ring_push q v)
      (fun r => (QueueImpl.Pushed S.Rep q C xs v r ⋆ room κ k) ⋆ spent (S.pushSteps C xs v)) :=
  S.push_spec L κ k q C xs v hk

/-- The pushed item `ys[i]` is one more of the first items of `ys`. -/
theorem pushed_take (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count) (q : Ptr) (C : Nat)
    (xs ys : List (BitVec 32)) {i j : Nat} (hi : i < ys.length) (hj : j = i + 1) :
    EUpd (S.Rep q C (xs ++ ys.take i ++ [ys[i]])) (S.Rep q C (xs ++ ys.take j)) :=
  atom_eq (by rw [hj, List.append_assoc, List.take_append_getElem hi])

/-- **`pushAll` with its step count, for every queue implementation, in both stack modes and on
every outcome**: it pushes the first `min ys.length (C - xs.length)` items of the slice and returns
that number, for exactly `pushAllSteps S C xs ys` credits (the declared counts of its pushes
included) and as many receipts, with room for the largest declared need of its pushes. No capacity
premise: on a queue that fills, the push that fails is paid and ends the loop. -/
def PushAllStmt : Prop :=
  ∀ (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count) (q : Ptr) (C : Nat) (xs ys : List (BitVec 32))
    (vs : Slice) (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat), vs.len.toNat = ys.length →
    pushAllRoom S C xs ys ≤ k →
    L.T ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ credits (pushAllSteps S C xs ys)) (pushAll q vs)
      (fun r => (⟪r.toNat = min ys.length (C - xs.length)⟫ ⋆
        (S.Rep q C (xs ++ ys.take (min ys.length (C - xs.length))) ⋆ up (arr vs.ptr ys) ⋆
          room κ k)) ⋆ spent (pushAllSteps S C xs ys))

end QueueAdt
