import QueueAdt.PushInv

/-!
# `pushAll` with its step count and stack need, for every queue implementation (P06)

`pushAll` is stated for **every** contract over the generated operations (`S : QueueImpl Ptr
(BitVec 32) Ring_push Ring_pop Ring_count`, `QueueAdt/Clients.lean`), with the declared counts of
the pushes in the bound and their largest declared stack need as the room, in both stack modes
(`L.T` for every `[L.Pushes κ]`: total under a budget, partial everywhere), and on every outcome:

* `pushAllSteps S C xs ys` and `pushAllRoom S C xs ys`, the steps and the stack need of `pushAll` of `ys` onto the
  queue `xs` of capacity `C`, are defined with the laws of the counts in `QueueAdt/PushSpec.lean`.
* `pushAll_spec`: `pushAll` pushes the first `min ys.length (C - xs.length)` items, returns that
  number, and pays exactly `pushAllSteps S C xs ys` credits, returning as many receipts. No
  capacity premise: when the queue fills, the run that fails (`error.Full`, caught by the
  `catch break`) still has its exact, bounded cost, and the queue holds the items pushed before.
* `pushAll_exact`: **under the capacity premise `xs.length + ys.length ≤ C`** every item is pushed,
  for `ys.length + 1` credits (one body run per item and the final test) plus the declared counts
  of the pushes (`pushesSteps`); `pushAll_total` is its statement where no meter runs.
* the `_free` theorems are the statements without steps or room, for pushes that need neither.
* `pushAll_spec_steps`, `pushAll_steps` read the counts off a run, `pushAll_spec_not_within`,
  `pushAll_not_within` show that they are tight (one credit fewer does not pay them).

The proof uses the contract only (`S.push_spec`). The loop's invariant is generated from the statement
(`QueueAdt/PushInv.lean`, `air2lean-invgen`): `fsym` takes the counted loop rule of every logic
(`FLogic.loop_exact`), splits the call's declared count off the credits held and joins the receipts
(sum laws, `docs/proof-automation.md`).

The counts are steps of the model (loop-body runs, SEM-05), not CPU time.
-/

namespace QueueAdt
open Zig Zig.FAssn Zig.Auto

section Steps

variable {H α : Type} {push : H → α → MemM (Except ErrName Unit)} {pop : H → MemM (Option α)}
  {len : H → MemM (BitVec 64)} (S : QueueImpl H α push pop len)

/-- The declared counts of the pushes of `ys` onto the queue `xs`, one after the other. -/
def pushesSteps (C : Nat) : List α → List α → Nat
  | _, [] => 0
  | xs, y :: ys => S.pushSteps C xs y + pushesSteps C (xs ++ [y]) ys

theorem pushAllSteps_pos (C : Nat) (xs ys : List α) : 1 ≤ pushAllSteps S C xs ys := by
  rw [pushAllSteps_eq]; omega

/-- **With room for every item**: one body run per item, the final test and the declared count
of every push. -/
theorem pushAllSteps_room (C : Nat) :
    ∀ (xs ys : List α), xs.length + ys.length ≤ C →
      pushAllSteps S C xs ys = ys.length + 1 + pushesSteps S C xs ys
  | _, [], _ => by simp [pushAllSteps, pushesSteps]
  | xs, y :: ys, h => by
    simp only [List.length_cons] at h
    rw [pushAllSteps, ite_eq_left (by omega),
      pushAllSteps_room C (xs ++ [y]) ys (by simp only [List.length_append, List.length_singleton]; omega),
      pushesSteps, List.length_cons]
    omega

/-- A `push` that runs no step declares no count for any sequence of pushes. -/
theorem pushesSteps_free (h0 : ∀ C xs v, S.pushSteps C xs v = 0) (C : Nat) :
    ∀ (xs ys : List α), pushesSteps S C xs ys = 0
  | _, [] => rfl
  | xs, y :: ys => by rw [pushesSteps, h0, pushesSteps_free h0 C (xs ++ [y]) ys]

/-- A `push` that runs no step: `pushAll` runs one body per item it pushes and one more (the push
that fails, or the final test). -/
theorem pushAllSteps_free (h0 : ∀ C xs v, S.pushSteps C xs v = 0) (C : Nat) :
    ∀ (xs ys : List α), pushAllSteps S C xs ys = min ys.length (C - xs.length) + 1
  | _, [] => by simp [pushAllSteps]
  | xs, y :: ys => by
    rw [pushAllSteps, h0, List.length_cons]
    split
    · rw [pushAllSteps_free h0 C (xs ++ [y]) ys, List.length_append, List.length_singleton]
      omega
    · omega

/-- A `push` that needs no stack: neither does `pushAll`. -/
theorem pushAllRoom_free (h0 : ∀ C xs v, S.pushRoom C xs v = 0) (C : Nat) :
    ∀ (xs ys : List α), pushAllRoom S C xs ys = 0
  | _, [] => rfl
  | xs, y :: ys => by rw [pushAllRoom, h0, pushAllRoom_free h0 C (xs ++ [y]) ys]; simp

end Steps

variable (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count) (q : Ptr) (C : Nat)
  (xs ys : List (BitVec 32)) (vs : Slice) (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat)

/-- **`pushAll` with its step count, for every queue implementation, in both stack modes and on
every outcome**: it pushes the first `min ys.length (C - xs.length)` items of the slice and returns
that number, for exactly `pushAllSteps S C xs ys` credits (the declared counts of its pushes
included) and as many receipts, with room for the largest declared need of its pushes. No capacity
premise: on a queue that fills, the push that fails is paid and ends the loop. -/
theorem pushAll_spec (hlen : vs.len.toNat = ys.length) (hneed : pushAllRoom S C xs ys ≤ k) :
    L.T ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ credits (pushAllSteps S C xs ys))
      (pushAll q vs)
      (fun r => (⟪r.toNat = min ys.length (C - xs.length)⟫ ⋆
        (S.Rep q C (xs ++ ys.take (min ys.length (C - xs.length))) ⋆ up (arr vs.ptr ys) ⋆
          room κ k)) ⋆ spent (pushAllSteps S C xs ys)) := by
  fsym [pushAll, ring_push, pushed_take_upd S q C xs ys]

/-- **`pushAll` under the capacity premise** `xs.length + ys.length ≤ C`, for every queue
implementation: every item is pushed, for `ys.length + 1` credits (one body run per item and the
final test) plus the declared counts of the pushes, and as many receipts. -/
theorem pushAll_exact (hlen : vs.len.toNat = ys.length) (hroom : xs.length + ys.length ≤ C)
    (hneed : pushAllRoom S C xs ys ≤ k) :
    L.T ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
        credits (ys.length + 1 + pushesSteps S C xs ys)) (pushAll q vs)
      (fun r => (⟪r = vs.len⟫ ⋆ (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys) ⋆ room κ k)) ⋆
        spent (ys.length + 1 + pushesSteps S C xs ys)) := by
  have h := pushAll_spec S q C xs ys vs L κ k hlen hneed
  rw [pushAllSteps_room S C xs ys hroom, show min ys.length (C - xs.length) = ys.length by omega,
    List.take_length] at h
  exact L.post h fun _ _ h => sep_mono_left (fun _ h => by
    obtain ⟨hr, h⟩ := sep_lift.mp h
    exact sep_lift.mpr ⟨BitVec.eq_of_toNat_eq (by omega), h⟩) h

/-- `pushAll` under the capacity premise where no meter runs, from the cost statement. -/
theorem pushAll_total (hlen : vs.len.toNat = ys.length) (hroom : xs.length + ys.length ≤ C)
    (hneed : pushAllRoom S C xs ys ≤ k) :
    L.T ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ unmetered) (pushAll q vs)
      (fun r => ((⟪r = vs.len⟫ ⋆ (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys) ⋆ room κ k)) ⋆
        spent (ys.length + 1 + pushesSteps S C xs ys)) ⋆ unmetered) :=
  L.of_credits_unmetered (pushAll_exact S q C xs ys vs L κ k hlen hroom hneed)

/-! The counts read off a run: total correctness, so the stack need is met under a budget. -/
section Runs

variable [κ.Budgeted] (hlen : vs.len.toNat = ys.length) (hneed : pushAllRoom S C xs ys ≤ k)
  {m : Mem} {r rF : Res} (hh : Holds m r rF)
  (hl : (S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) r) (hseq : m.FSeq) (hc : CreditFree r rF)
include hlen hneed hh hl hseq hc

/-- **`pushAll` under the capacity premise runs exactly `ys.length + 1` steps plus the declared
counts of its pushes**: from any credit-free start `m` that holds the queue, the slice and the
room (`r`) and a frame `rF`, it returns the slice's length after exactly that many steps, and the
live bytes of its final memory are the frame's and a part `r'` that holds the queue with every item
pushed. -/
theorem pushAll_steps (hroom : xs.length + ys.length ≤ C) :
    ∃ m', (pushAll q vs).run m = pure (vs.len, m') ∧
      m'.ticks = m.ticks + (ys.length + 1 + pushesSteps S C xs ys) ∧
      ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
        (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys) ⋆ room κ k) r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := FTotalTriple.ticks_eq_post
    (pushAll_exact S q C xs ys vs .total κ k hlen hroom hneed) hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩

/-- **The bound of `pushAll` under the capacity premise is tight**: from any credit-free start that
holds the queue, the slice and the room, one credit fewer does not pay it, whatever the
postcondition. -/
theorem pushAll_not_within (hroom : xs.length + ys.length ≤ C) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
      credits (ys.length + pushesSteps S C xs ys)) (pushAll q vs) Q :=
  FTotalTriple.not_fewer_credits (pushAll_exact S q C xs ys vs .total κ k hlen hroom hneed)
    (by omega) hh hl hseq hc

/-- **`pushAll` runs exactly `pushAllSteps S C xs ys` steps**: from any credit-free start `m` that
holds the queue, the slice and the room (`r`) and a frame `rF`, it returns the number of items
pushed after exactly that many steps, and the live bytes of its final memory are the frame's and a
part `r'` that holds the queue with those items pushed. -/
theorem pushAll_spec_steps :
    ∃ v m', (pushAll q vs).run m = pure (v, m') ∧ v.toNat = min ys.length (C - xs.length) ∧
      m'.ticks = m.ticks + pushAllSteps S C xs ys ∧
      ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
        (S.Rep q C (xs ++ ys.take (min ys.length (C - xs.length))) ⋆ up (arr vs.ptr ys) ⋆
          room κ k) r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := FTotalTriple.ticks_eq_post
    (pushAll_spec S q C xs ys vs .total κ k hlen hneed) hh hl hseq hc
  obtain ⟨hv, hl'⟩ := sep_lift.mp hq
  exact ⟨v, m', hr, hv, ht, r', hd', hm, hl', hs'⟩

/-- **The count of `pushAll` is tight**: from any credit-free start that holds the queue, the slice
and the room, one credit fewer does not pay it, whatever the postcondition. -/
theorem pushAll_spec_not_within (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
      credits (pushAllSteps S C xs ys - 1)) (pushAll q vs) Q :=
  FTotalTriple.not_fewer_credits (pushAll_spec S q C xs ys vs .total κ k hlen hneed)
    (by have := pushAllSteps_pos S C xs ys; omega) hh hl hseq hc

end Runs

/-! A zero cost and a zero stack need of just these pushes give the statements without either. For
a queue with free pushes on every input, `pushesSteps_free` and `pushAllRoom_free` discharge the
conditions. -/
section FreePushes

variable (hz : pushesSteps S C xs ys = 0) (hs : pushAllRoom S C xs ys = 0)
  (hlen : vs.len.toNat = ys.length) (hroom : xs.length + ys.length ≤ C)
include hz hs hlen hroom

theorem pushAll_exact_free :
    FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys)) ⋆ credits (ys.length + 1)) (pushAll q vs)
      (fun r => (⟪r = vs.len⟫ ⋆ (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys))) ⋆
        spent (ys.length + 1)) := by
  have h : FTotalTriple _ _ _ :=
    pushAll_exact S q C xs ys vs .total (.budget 0 0 0) 0 hlen hroom (Nat.le_of_eq hs)
  simpa only [hz, Nat.add_zero, room_zero, Zig.sep_emp_eq] using h

theorem pushAll_total_free :
    FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys)) ⋆ plain) (pushAll q vs)
      (fun r => ((⟪r = vs.len⟫ ⋆ (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys))) ⋆
        spent (ys.length + 1)) ⋆ plain) :=
  (pushAll_exact_free S q C xs ys vs hz hs hlen hroom).of_credits_plain

variable {m : Mem} {r rF : Res} (hh : Holds m r rF) (hl : (S.Rep q C xs ⋆ up (arr vs.ptr ys)) r)
  (hseq : m.FSeq) (hc : CreditFree r rF)
include hh hl hseq hc

theorem pushAll_steps_free :
    ∃ m', (pushAll q vs).run m = pure (vs.len, m') ∧ m'.ticks = m.ticks + (ys.length + 1) ∧
      ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
        (S.Rep q C (xs ++ ys) ⋆ up (arr vs.ptr ys)) r' ∧ m'.FSeq := by
  have h := pushAll_steps S q C xs ys vs (.budget 0 0 0) 0 hlen (Nat.le_of_eq hs) hh
    (by simpa only [room_zero, Zig.sep_emp_eq] using hl) hseq hc hroom
  simpa only [hz, Nat.add_zero, room_zero, Zig.sep_emp_eq] using h

theorem pushAll_not_within_free (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys)) ⋆ credits ys.length) (pushAll q vs) Q :=
  FTotalTriple.not_fewer_credits (pushAll_exact_free S q C xs ys vs hz hs hlen hroom)
    (by omega) hh hl hseq hc

end FreePushes

end QueueAdt
