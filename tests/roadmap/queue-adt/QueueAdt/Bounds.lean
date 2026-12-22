import QueueAdt.Clients

/-!
# `pushAll` with its step count and stack need, for every queue implementation (P06)

`pushAll` is stated for **every** contract over the generated operations (`S : QueueImpl Ptr
(BitVec 32) Ring_push Ring_pop Ring_count`, `QueueAdt/Clients.lean`), with the declared counts of
the pushes in the bound and their largest declared stack need as the room, in both stack modes
(`L.T` for every `[L.Pushes κ]`: total under a budget, partial everywhere), and on every outcome:

* `pushAllSteps S C xs ys`: the steps of `pushAll` of `ys` onto the queue `xs` of capacity `C`.
  Each item costs one run of the loop's body and the declared count of its `push`
  (`S.pushSteps`); the loop ends after the final test, or at the first `push` that fails (a full
  queue): that push is paid, and nothing after it runs.
* `pushAllRoom S C xs ys`: the stack need, the largest declared need of a `push` that runs
  (`S.pushRoom`): each push gives its room back before the next.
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

The proof uses the contract only (`S.push_spec`): the loop is walked by the library's ghost-measure
loop rule (`FLogic.loop_ghost_room`) with an invariant that holds the credits of the steps left,
and each body run by `fsym`, which splits the call's declared count off the credits held and joins
the receipts (sum laws, `docs/proof-automation.md`).

The counts are steps of the model (loop-body runs, SEM-05), not CPU time.
-/

namespace QueueAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

section Steps

variable {H α : Type} {push : H → α → MemM (Except ErrName Unit)} {pop : H → MemM (Option α)}
  {len : H → MemM (BitVec 64)} (S : QueueImpl H α push pop len)

/-- The steps of `pushAll` of `ys` onto the queue `xs` of capacity `C`: per item one run of the
loop's body and the declared count of its `push`; after a `push` that fails (a full queue) the
loop ends, after the last item it runs its final test. -/
def pushAllSteps (C : Nat) : List α → List α → Nat
  | _, [] => 1
  | xs, y :: ys => 1 + S.pushSteps C xs y + if xs.length < C then pushAllSteps C (xs ++ [y]) ys else 0

/-- The declared counts of the pushes of `ys` onto the queue `xs`, one after the other. -/
def pushesSteps (C : Nat) : List α → List α → Nat
  | _, [] => 0
  | xs, y :: ys => S.pushSteps C xs y + pushesSteps C (xs ++ [y]) ys

theorem pushAllSteps_pos (C : Nat) (xs ys : List α) : 1 ≤ pushAllSteps S C xs ys := by
  cases ys <;> simp only [pushAllSteps] <;> omega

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

/-- A `push` that needs no stack: neither does `pushAll`. -/
theorem pushAllRoom_free (h0 : ∀ C xs v, S.pushRoom C xs v = 0) (C : Nat) :
    ∀ (xs ys : List α), pushAllRoom S C xs ys = 0
  | _, [] => rfl
  | xs, y :: ys => by rw [pushAllRoom, h0, pushAllRoom_free h0 C (xs ++ [y]) ys]; simp

end Steps

variable (S : QueueImpl Ptr (BitVec 32) Ring_push Ring_pop Ring_count) (q : Ptr) (C : Nat)
  (xs ys : List (BitVec 32)) (vs : Slice) (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat)

/-- The steps left when `ys.length - n` items are passed (`n` items left). -/
def restSteps (n : Nat) : Nat :=
  pushAllSteps S C (xs ++ ys.take (ys.length - n)) (ys.drop (ys.length - n))

/-- The invariant of `pushAll`'s loop with `n` items left (the ghost measure): the items passed
are pushed, every push so far had room, and the credits of the steps left are held next to the
receipts of the steps run. -/
def allInv (s : pushAllLocals) (n : Nat) : FAssn :=
  ⟪n = ys.length - s.n.toNat ∧ s.n.toNat ≤ ys.length ∧
    (s.n.toNat = 0 ∨ xs.length + s.n.toNat ≤ C) ∧ restSteps S C xs ys n ≤ pushAllSteps S C xs ys⟫ ⋆
    ((S.Rep q C (xs ++ ys.take s.n.toNat) ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
      (credits (restSteps S C xs ys n) ⋆ spent (pushAllSteps S C xs ys - restSteps S C xs ys n)))

/-- The loop's exit: the counter is the number of items pushed, which is every item or as many as
there was room for, and every step is paid. -/
def allPost (r : pushAllExit × pushAllLocals) : FAssn :=
  ⟪r.1 = .br4 ∧ r.2.n.toNat = min ys.length (C - xs.length)⟫ ⋆
    ((S.Rep q C (xs ++ ys.take r.2.n.toNat) ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ spent (pushAllSteps S C xs ys))

attribute [local fsym_arith] List.length_take List.length_append

/-- The steps left before item `k`, split: its body run, its `push` and, when the push has room,
the steps after it. -/
theorem restSteps_succ {k m : Nat} (hk : k < ys.length) (hm : m + 1 = ys.length - k) :
    restSteps S C xs ys (m + 1) = 1 + S.pushSteps C (xs ++ ys.take k) ys[k] +
      if xs.length + k < C then restSteps S C xs ys m else 0 := by
  have e1 : ys.length - (m + 1) = k := by omega
  have e2 : ys.length - m = k + 1 := by omega
  rw [restSteps, restSteps, e1, e2, List.drop_eq_getElem_cons hk, pushAllSteps,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.append_assoc]
  simp only [List.length_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]

/-- The steps left after the last item: the final test. -/
theorem restSteps_zero : restSteps S C xs ys 0 = 1 := by
  simp [restSteps, pushAllSteps]

/-- A body run with an item left and room for it: the tick, the `push` and the steps after it. -/
theorem all_step_room (s : pushAllLocals) (m : Nat) (hk : s.n.toNat < ys.length)
    (hm : m + 1 = ys.length - s.n.toNat) (hc : xs.length + s.n.toNat < C)
    (hrest : restSteps S C xs ys (m + 1) =
      1 + S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat] + restSteps S C xs ys m)
    (hle : restSteps S C xs ys (m + 1) ≤ pushAllSteps S C xs ys)
    (hr : S.pushRoom C (xs ++ ys.take s.n.toNat) ys[s.n.toNat] ≤ k)
    (hlen : vs.len.toNat = ys.length) :
    L.T (((S.Rep q C (xs ++ ys.take s.n.toNat) ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
        ((credits 1 ⋆ credits (S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat])) ⋆
          credits (restSteps S C xs ys m))) ⋆
        spent (pushAllSteps S C xs ys - restSteps S C xs ys (m + 1)))
      ((pushAll.loop5 q vs).run s)
      (floopNext pushAll.again5 (allInv S q C xs ys vs κ k) (allPost S q C xs ys vs κ k) (m + 1)) := by
  unfold pushAll.loop5 floopNext allInv
  fsym [S.push_spec, pushed_take_upd S q C xs ys]

/-- A body run with an item left and no room for it: the tick and the `push`, which fails; the
loop ends with the items pushed so far. -/
theorem all_step_full (s : pushAllLocals) (m : Nat) (hk : s.n.toNat < ys.length)
    (hc : ¬ (xs ++ ys.take s.n.toNat).length < C)
    (hrest : restSteps S C xs ys (m + 1) =
      1 + S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat])
    (hle : restSteps S C xs ys (m + 1) ≤ pushAllSteps S C xs ys)
    (hr : S.pushRoom C (xs ++ ys.take s.n.toNat) ys[s.n.toNat] ≤ k)
    (hlen : vs.len.toNat = ys.length) :
    L.T (((S.Rep q C (xs ++ ys.take s.n.toNat) ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆
        (credits 1 ⋆ credits (S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat]))) ⋆
        spent (pushAllSteps S C xs ys - restSteps S C xs ys (m + 1)))
      ((pushAll.loop5 q vs).run s)
      (floopNext pushAll.again5 (allInv S q C xs ys vs κ k) (allPost S q C xs ys vs κ k) (m + 1)) := by
  unfold pushAll.loop5 floopNext allInv allPost
  fsym [S.push_spec]

/-- The last body run: the final test, and the loop ends with every item pushed. -/
theorem all_step_last (s : pushAllLocals) (hk : s.n.toNat = ys.length)
    (hroom : s.n.toNat = 0 ∨ xs.length + s.n.toNat ≤ C) (hle : 1 ≤ pushAllSteps S C xs ys)
    (hlen : vs.len.toNat = ys.length) :
    L.T (((S.Rep q C (xs ++ ys.take s.n.toNat) ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ credits 1) ⋆
        spent (pushAllSteps S C xs ys - 1))
      ((pushAll.loop5 q vs).run s)
      (floopNext pushAll.again5 (allInv S q C xs ys vs κ k) (allPost S q C xs ys vs κ k) 0) := by
  unfold pushAll.loop5 floopNext allInv allPost
  fsym

/-- **One run of `pushAll`'s loop body** from the invariant, on every outcome. -/
theorem all_step (hlen : vs.len.toNat = ys.length) (hneed : pushAllRoom S C xs ys ≤ k)
    (s : pushAllLocals) (n : Nat) :
    L.T (allInv S q C xs ys vs κ k s n) ((pushAll.loop5 q vs).run s)
      (floopNext pushAll.again5 (allInv S q C xs ys vs κ k) (allPost S q C xs ys vs κ k) n) := by
  refine L.lift fun ⟨hn, hk, hroom, hle⟩ => ?_
  rcases Nat.lt_or_ge s.n.toNat ys.length with hk' | hk'
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs := restSteps_succ S C xs ys hk' (by omega : m + 1 = ys.length - s.n.toNat)
    have hr := Nat.le_trans (pushRoom_le S C xs ys _ hk' hroom) hneed
    by_cases hc : xs.length + s.n.toNat < C
    · simp only [hc, ↓reduceIte] at hs
      refine L.pre (all_step_room S q C xs ys vs L κ k s m hk' (by omega) hc hs hle hr hlen)
        fun _ h => ?_
      rw [show credits (restSteps S C xs ys (m + 1)) = ((credits 1 ⋆
          credits (S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat])) ⋆
          credits (restSteps S C xs ys m)) by rw [hs, credits_add, credits_add]] at h
      exact ac_cast h (by ac_rfl)
    · simp only [hc, ↓reduceIte, Nat.add_zero] at hs
      refine L.pre (all_step_full S q C xs ys vs L κ k s m hk'
        (by simp only [List.length_append, List.length_take]; omega) hs hle hr hlen) fun _ h => ?_
      rw [show credits (restSteps S C xs ys (m + 1)) = (credits 1 ⋆
          credits (S.pushSteps C (xs ++ ys.take s.n.toNat) ys[s.n.toNat])) by
        rw [hs, credits_add]] at h
      exact ac_cast h (by ac_rfl)
  · obtain rfl : n = 0 := by omega
    refine L.pre (all_step_last S q C xs ys vs L κ k s (by omega) hroom (pushAllSteps_pos S C xs ys)
      hlen) fun _ h => ?_
    rw [restSteps_zero] at h
    exact ac_cast h (by ac_rfl)

/-- **The generated loop of `pushAll` with its step count**, for every queue implementation: it
pushes the first `min ys.length (C - xs.length)` items and pays `pushAllSteps S C xs ys`. -/
theorem all_loop (hlen : vs.len.toNat = ys.length) (hneed : pushAllRoom S C xs ys ≤ k)
    {mb : Lean.Order.MonoBind (MM pushAllLocals)} (s : pushAllLocals) (hs : s.n = 0) :
    L.T ((S.Rep q C xs ⋆ up (arr vs.ptr ys) ⋆ room κ k) ⋆ credits (pushAllSteps S C xs ys))
      ((@Zig.loop (MM pushAllLocals) _ _ mb _ (pushAll.loop5 q vs) pushAll.again5).run s)
      (fun r => FAssn.ex fun t : pushAllLocals =>
        ⟪r = (.br4, t) ∧ t.n.toNat = min ys.length (C - xs.length)⟫ ⋆
          ((S.Rep q C (xs ++ ys.take (min ys.length (C - xs.length))) ⋆ up (arr vs.ptr ys) ⋆
            room κ k) ⋆ spent (pushAllSteps S C xs ys))) :=
  L.conseq (FLogic.loop_ghost_room (κ := κ) _ _ (all_step S q C xs ys vs L κ k hlen hneed)
      s ys.length)
    (fun _ h => by
      have e : restSteps S C xs ys ys.length = pushAllSteps S C xs ys := by simp [restSteps]
      have h0 : s.n.toNat = 0 := by simp [hs]
      rw [allInv, h0, e, Nat.sub_self, spent_zero, List.take_zero, List.append_nil]
      exact sep_lift.mpr ⟨⟨by omega, by omega, Or.inl rfl, Nat.le_refl _⟩,
        sep_mono_right (fun _ h => sep_emp.mpr h) h⟩)
    fun ⟨e, t⟩ _ h => by
      simp only [allPost] at h
      obtain ⟨⟨he, ht⟩, h⟩ := sep_lift.mp h
      rw [ht] at h
      exact ⟨t, sep_lift.mpr ⟨⟨by rw [he], ht⟩, h⟩⟩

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
  unfold pushAll
  fsym [all_loop S q C xs ys vs L κ k hlen hneed]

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
  simpa only [hz, Nat.add_zero, room_zero, Full.sep_emp_eq] using h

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
    (by simpa only [room_zero, Full.sep_emp_eq] using hl) hseq hc hroom
  simpa only [hz, Nat.add_zero, room_zero, Full.sep_emp_eq] using h

theorem pushAll_not_within_free (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple ((S.Rep q C xs ⋆ up (arr vs.ptr ys)) ⋆ credits ys.length) (pushAll q vs) Q :=
  FTotalTriple.not_fewer_credits (pushAll_exact_free S q C xs ys vs hz hs hlen hroom)
    (by omega) hh hl hseq hc

end FreePushes

end QueueAdt
