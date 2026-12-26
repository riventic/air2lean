import Air2Lean.SemTree

/-!
# The rows of the thread model as trees

A call that a row of `Air2Lean/StdModels.lean` binds to the thread model (`boundFn?`) runs the row's operation
on both sides of a certificate: the interpreter by `Sem.evalBound`, the generated code by the call that
`FCtx.lowerThreadCall` emits. Both are in `Zig.CM Tgt σ`, with the interpreter's frame or the generated locals as `σ`,
which no such operation reads or writes. So each is a lifted tree, the same one for every `σ`:

* `RowCall` lists the operations on the values of the generated code, and `RowCall.run` is the emitted call;
* `RowCall.run_eq` is the one law: for every row, every `σ` and every argument, the call is `RowCall.tree`.

A step rewrites with the law at each operation (`Cert.spawnC_tree`, …, each one instance of it): the two sides
then have the same tree, and nothing about the operation is unfolded. A loop (`os_unfair_lock_lock`) or a
recursion over a group's tasks is inside of the tree.

`SameTree` is the relation behind it, with a rule per constructor of a step. `FrameFree` (one step, no
frame) is its diagonal; the renaming theorem uses it (`Air2Lean/Renumber.lean`).
-/

namespace Air2Lean.Sem

open Zig (ConcM CM)

variable {Tgt : Type}

/-! ## Steps without locals -/

section SameTree

/-- The two steps run one tree, which neither reads nor writes their locals. -/
def SameTree {σ₁ σ₂ α : Type} (x : CM Tgt σ₁ α) (y : CM Tgt σ₂ α) : Prop :=
  ∃ t : ConcM Tgt α, x = StateT.lift t ∧ y = StateT.lift t

namespace SameTree
variable {σ₁ σ₂ α β : Type}

theorem lift (t : ConcM Tgt α) : SameTree (StateT.lift t : CM Tgt σ₁ α) (StateT.lift t : CM Tgt σ₂ α) := ⟨t, rfl, rfl⟩

private theorem pure_lift {σ : Type} (a : α) : (Pure.pure a : CM Tgt σ α) = StateT.lift (Pure.pure a) := by
  apply StateT.ext; intro s; simp only [StateT.run_pure, StateT.run_lift, pure_bind]

theorem pure (a : α) : SameTree (Pure.pure a : CM Tgt σ₁ α) (Pure.pure a : CM Tgt σ₂ α) :=
  ⟨_, pure_lift a, pure_lift a⟩

private theorem bind_lift {σ : Type} {t : ConcM Tgt α} {k : α → CM Tgt σ β} {u : α → ConcM Tgt β}
    (h : ∀ a, k a = StateT.lift (u a)) : (StateT.lift t >>= k : CM Tgt σ β) = StateT.lift (t >>= u) := by
  apply StateT.ext; intro s
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact bind_congr fun a => by rw [h a, StateT.run_lift]

theorem bind {x : CM Tgt σ₁ α} {y : CM Tgt σ₂ α} {k : α → CM Tgt σ₁ β} {l : α → CM Tgt σ₂ β} (h : SameTree x y)
    (hk : ∀ a, SameTree (k a) (l a)) : SameTree (x >>= k) (y >>= l) := by
  obtain ⟨t, rfl, rfl⟩ := h
  exact ⟨t >>= fun a => Classical.choose (hk a), bind_lift fun a => (Classical.choose_spec (hk a)).1,
    bind_lift fun a => (Classical.choose_spec (hk a)).2⟩

theorem map {x : CM Tgt σ₁ α} {y : CM Tgt σ₂ α} (g : α → β) (h : SameTree x y) : SameTree (g <$> x) (g <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => pure _

theorem ite {c : Prop} [Decidable c] {x₁ x₂ : CM Tgt σ₁ α} {y₁ y₂ : CM Tgt σ₂ α} (h₁ : SameTree x₁ y₁)
    (h₂ : SameTree x₂ y₂) : SameTree (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  split
  · exact h₁
  · exact h₂

theorem loop {x : CM Tgt σ₁ α} {y : CM Tgt σ₂ α} {again : α → Bool} (h : SameTree x y) :
    SameTree (Zig.loop x again) (Zig.loop y again) := by
  letI : SpawnTargets Tgt := .ofTask .available (fun _ => none) fun _ _ => none
  obtain ⟨t, rfl, rfl⟩ := h
  have key {σ : Type} : (Zig.loop (StateT.lift t) again : CM Tgt σ α) =
      StateT.lift (Prod.fst <$> (Zig.loop (StateT.lift t : CM Tgt Unit α) again).run ()) := by
    apply StateT.ext; intro s
    rw [loop_comm (StateT.lift t) (StateT.lift t : CM Tgt Unit α) again again id (fun _ => s)
      (fun _ => by simp only [StateT.run_lift, map_bind, map_pure, mapRes, id]) (fun _ => rfl) ()]
    simp only [StateT.run_lift, map_eq_pure_bind, bind_assoc, pure_bind, mapRes, id]
  exact ⟨_, key, key⟩

theorem forIn {ι : Type} {k : ι → β → CM Tgt σ₁ (ForInStep β)} {l : ι → β → CM Tgt σ₂ (ForInStep β)}
    (hk : ∀ a b, SameTree (k a b) (l a b)) :
    ∀ (as : List ι) (b : β), SameTree (ForIn.forIn as b k) (ForIn.forIn as b l)
  | [], b => by rw [List.forIn_nil, List.forIn_nil]; exact pure _
  | a :: as, b => by
    rw [List.forIn_cons, List.forIn_cons]
    refine (hk a b).bind fun r => ?_
    cases r with
    | done b => exact pure _
    | yield b => exact forIn hk as b

theorem forInArray {ι : Type} {k : ι → β → CM Tgt σ₁ (ForInStep β)} {l : ι → β → CM Tgt σ₂ (ForInStep β)}
    (hk : ∀ a b, SameTree (k a b) (l a b)) (as : Array ι) (b : β) :
    SameTree (ForIn.forIn as b k) (ForIn.forIn as b l) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]; exact forIn hk _ _

end SameTree

/-- The step neither reads nor writes the frame. -/
abbrev FrameFree {σ α : Type} (x : CM Tgt σ α) : Prop := SameTree x x

end SameTree

/-! ## The operations of the rows -/

/-- An operation of the thread model that a row binds a call to, on the values of the generated code. The result
type is the generated call's. The model has one `Zig.Io`, which no operation reads. -/
inductive RowCall (Tgt : Type) : Type → Type
  | spawn (policy : Zig.SpawnPolicy) (t : Tgt) : RowCall Tgt (Except Zig.ErrName Zig.ThreadId)
  | join (h : Zig.ThreadId) : RowCall Tgt Unit
  | detach (h : Zig.ThreadId) : RowCall Tgt Unit
  /-- `x`: the bits of the expected value. -/
  | futexWait (o : Zig.ByteOrder) (p : Zig.Ptr) (x : BitVec 32) : RowCall Tgt (Except Zig.ErrName Unit)
  | futexWaitU (o : Zig.ByteOrder) (p : Zig.Ptr) (x : BitVec 32) : RowCall Tgt Unit
  | futexWake (p : Zig.Ptr) (n : BitVec 32) : RowCall Tgt Unit
  | osLock (p : Zig.Ptr) : RowCall Tgt Unit
  | osUnlock (p : Zig.Ptr) : RowCall Tgt Unit
  | osTryLock (p : Zig.Ptr) : RowCall Tgt Bool
  /-- `eager`: the task as the caller runs it. -/
  | groupAsync (policy : Zig.SpawnPolicy) (g : Zig.Ptr) (t : Tgt) (eager : ConcM Tgt Unit) : RowCall Tgt Unit
  | groupConcurrent (policy : Zig.SpawnPolicy) (g : Zig.Ptr) (t : Tgt) : RowCall Tgt (Except Zig.ErrName Unit)
  | groupAwait (g : Zig.Ptr) : RowCall Tgt (Except Zig.ErrName Unit)
  | groupCancel (g : Zig.Ptr) : RowCall Tgt Unit
  | checkCancel : RowCall Tgt (Except Zig.ErrName Unit)

namespace RowCall
variable {σ α : Type}

/-- The call that the generated code makes (`FCtx.lowerThreadCall`), with the locals `σ`. -/
def run : RowCall Tgt α → CM Tgt σ α
  | .spawn policy t => Zig.spawnWithPolicyC policy t
  | .join h => Zig.joinC h
  | .detach h => Zig.detachC h
  | .futexWait .little p x => Zig.futexWaitCancelableC ⟨⟩ p x
  | .futexWait .big p x => Zig.futexWaitCancelableCOf .big ⟨⟩ p x
  | .futexWaitU .little p x => Zig.futexWaitC ⟨⟩ p x
  | .futexWaitU .big p x => Zig.futexWaitCOf .big ⟨⟩ p x
  | .futexWake p n => Zig.futexWakeC ⟨⟩ p n
  | .osLock p => Zig.osUnfairLockC p
  | .osUnlock p => Zig.osUnfairUnlockC p
  | .osTryLock p => Zig.osUnfairTryLockC p
  | .groupAsync policy g t eager => Zig.groupAsyncWithPolicyC policy g ⟨⟩ t eager
  | .groupConcurrent policy g t => Zig.groupConcurrentWithPolicyC policy g ⟨⟩ t
  | .groupAwait g => Zig.groupAwaitC g ⟨⟩
  | .groupCancel g => Zig.groupCancelC g ⟨⟩
  | .checkCancel => Zig.checkCancelC ⟨⟩

/-- The tree of the call. A step rewrites to it and does not unfold it. -/
def tree (c : RowCall Tgt α) : ConcM Tgt α := Prod.fst <$> (c.run : CM Tgt Unit α).run ()

end RowCall

section Rows
variable {σ₁ σ₂ : Type}

theorem groupRequest_same : ∀ (n : Nat) (tids : List Zig.ThreadId),
    SameTree (Zig.groupRequestFrom n tids : CM Tgt σ₁ Unit) (Zig.groupRequestFrom n tids : CM Tgt σ₂ Unit)
  | 0, _ => .pure _
  | n + 1, _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => groupRequest_same n _

theorem lateCancel_same : SameTree (Zig.lateCancelC : CM Tgt σ₁ _) (Zig.lateCancelC : CM Tgt σ₂ _) := by
  unfold Zig.lateCancelC
  repeat' (first
    | exact .pure _
    | exact .lift _
    | (with_reducible refine .bind ?_ fun _ => ?_)
    | (with_reducible refine .ite ?_ ?_))

theorem groupAwaitTask_same : ∀ tids : List Zig.ThreadId,
    SameTree (Zig.groupAwaitTaskC tids : CM Tgt σ₁ _) (Zig.groupAwaitTaskC tids : CM Tgt σ₂ _)
  | [] => lateCancel_same
  | tid :: rest => by
    have ih := groupAwaitTask_same rest
    unfold Zig.groupAwaitTaskC
    repeat' (first
      | exact .pure _
      | exact .lift _
      | exact ih
      | exact groupRequest_same _ _
      | (with_reducible refine .bind ?_ fun _ => ?_)
      | (with_reducible refine .ite ?_ ?_)
      | (with_reducible refine .forIn (fun _ _ => ?_) _ _)
      | dsimp only)

/-- The call of a row does not depend on the locals around it. -/
theorem RowCall.same {α : Type} (c : RowCall Tgt α) : SameTree (c.run : CM Tgt σ₁ α) (c.run : CM Tgt σ₂ α) := by
  cases c
  case' spawn policy _ => cases policy
  case' groupConcurrent policy _ _ => cases policy
  case' futexWait o _ _ => cases o
  case' futexWaitU o _ _ => cases o
  all_goals
    simp only [RowCall.run, Zig.spawnWithPolicyC, Zig.spawnC, Zig.spawnOutcomeC, Zig.assignmentChoiceC,
      Zig.joinC, Zig.detachC, Zig.futexWaitCancelableC, Zig.futexWaitCancelableCOf, Zig.futexWaitC, Zig.futexWaitCOf,
      Zig.futexWakeC, Zig.osUnfairLockC, Zig.osUnfairLockTry, Zig.osUnfairWaitC, Zig.osUnfairUnlockC,
      Zig.osUnfairReleaseC, Zig.osUnfairTryLockC, Zig.osUnfairTryC, Zig.threadFutexWakeC,
      Zig.groupAsyncWithPolicyC, Zig.groupAsyncOutcomeC, Zig.groupAsyncC, Zig.groupDeferC,
      Zig.groupConcurrentWithPolicyC, Zig.groupConcurrentC, Zig.groupConcurrentOutcomeC, Zig.groupAwaitC,
      Zig.groupCancelC, Zig.groupRequestC, Zig.checkCancelC]
    repeat' (first
      | exact .pure _
      | exact .lift _
      | exact lateCancel_same
      | exact groupRequest_same _ _
      | exact groupAwaitTask_same _
      | (with_reducible refine .bind ?_ fun _ => ?_)
      | (with_reducible refine .map _ ?_)
      | (with_reducible refine .ite ?_ ?_)
      | (with_reducible refine .loop ?_)
      | (with_reducible refine .forInArray (fun _ _ => ?_) _ _)
      | dsimp only
      | split)

/-- **The law of the rows.** For every row, every argument and all locals, the call of the generated code is its
tree. -/
theorem RowCall.run_eq {σ α : Type} (c : RowCall Tgt α) : (c.run : CM Tgt σ α) = StateT.lift c.tree := by
  obtain ⟨t, h₁, h₂⟩ := c.same (σ₁ := σ) (σ₂ := Unit)
  rw [h₁, RowCall.tree, h₂]
  congr 1
  simp only [StateT.run_lift, map_bind, map_pure, bind_pure]

end Rows

/-! ## The law at each operation, as a rewrite

The right sides are trees of `RowCall`, so no rewrite applies to its own result. -/

namespace Cert
variable {σ α : Type} {n : Nat}

theorem spawnC_tree (t : Tgt) : (Zig.spawnC t : CM Tgt σ _) = StateT.lift (RowCall.spawn .available t).tree :=
  (RowCall.spawn .available t).run_eq
theorem spawnWithPolicyC_tree (policy : Zig.SpawnPolicy) (t : Tgt) :
    (Zig.spawnWithPolicyC policy t : CM Tgt σ _) = StateT.lift (RowCall.spawn policy t).tree :=
  (RowCall.spawn policy t).run_eq
theorem joinC_tree (h : Zig.ThreadId) : (Zig.joinC h : CM Tgt σ Unit) = StateT.lift (RowCall.join h).tree :=
  RowCall.run_eq (Tgt := Tgt) (.join h)
theorem detachC_tree (h : Zig.ThreadId) : (Zig.detachC h : CM Tgt σ Unit) = StateT.lift (RowCall.detach h).tree :=
  RowCall.run_eq (Tgt := Tgt) (.detach h)

/-- A wait reads the bits of the expected value alone. (`rw`, as the answer's type names the op.) -/
private theorem bits_setWidth (x : BitVec 32) : (Zig.Packed.toBits x).setWidth 32 = x := BitVec.setWidth_eq x

theorem futexWaitC_tree [Zig.Packed α n] (io : Zig.Io) (p : Zig.Ptr) (x : α) : (Zig.futexWaitC io p x : CM Tgt σ Unit) =
    StateT.lift (RowCall.futexWaitU .little p ((Zig.Packed.toBits x).setWidth 32)).tree := by
  rw [← RowCall.run_eq]
  simp only [RowCall.run, Zig.futexWaitC]
  rw [bits_setWidth]
theorem futexWaitCOf_tree [Zig.Packed α n] (io : Zig.Io) (p : Zig.Ptr) (x : α) :
    (Zig.futexWaitCOf .big io p x : CM Tgt σ Unit) =
      StateT.lift (RowCall.futexWaitU .big p ((Zig.Packed.toBits x).setWidth 32)).tree := by
  rw [← RowCall.run_eq]
  simp only [RowCall.run, Zig.futexWaitCOf]
  rw [bits_setWidth]
theorem futexWaitCancelableC_tree [Zig.Packed α n] (io : Zig.Io) (p : Zig.Ptr) (x : α) :
    (Zig.futexWaitCancelableC io p x : CM Tgt σ _) =
      StateT.lift (RowCall.futexWait .little p ((Zig.Packed.toBits x).setWidth 32)).tree := by
  rw [← RowCall.run_eq]
  simp only [RowCall.run, Zig.futexWaitCancelableC, Zig.futexWaitC]
  rw [bits_setWidth]
theorem futexWaitCancelableCOf_tree [Zig.Packed α n] (io : Zig.Io) (p : Zig.Ptr) (x : α) :
    (Zig.futexWaitCancelableCOf .big io p x : CM Tgt σ _) =
      StateT.lift (RowCall.futexWait .big p ((Zig.Packed.toBits x).setWidth 32)).tree := by
  rw [← RowCall.run_eq]
  simp only [RowCall.run, Zig.futexWaitCancelableCOf, Zig.futexWaitCOf]
  rw [bits_setWidth]
theorem futexWakeC_tree (io : Zig.Io) (p : Zig.Ptr) (k : BitVec 32) :
    (Zig.futexWakeC io p k : CM Tgt σ Unit) = StateT.lift (RowCall.futexWake p k).tree :=
  RowCall.run_eq (Tgt := Tgt) (.futexWake p k)

theorem osUnfairLockC_tree (p : Zig.Ptr) : (Zig.osUnfairLockC p : CM Tgt σ Unit) = StateT.lift (RowCall.osLock p).tree :=
  RowCall.run_eq (Tgt := Tgt) (.osLock p)
theorem osUnfairUnlockC_tree (p : Zig.Ptr) :
    (Zig.osUnfairUnlockC p : CM Tgt σ Unit) = StateT.lift (RowCall.osUnlock p).tree := RowCall.run_eq (Tgt := Tgt) (.osUnlock p)
theorem osUnfairTryLockC_tree (p : Zig.Ptr) :
    (Zig.osUnfairTryLockC p : CM Tgt σ Bool) = StateT.lift (RowCall.osTryLock p).tree := RowCall.run_eq (Tgt := Tgt) (.osTryLock p)

theorem groupAsyncWithPolicyC_tree (policy : Zig.SpawnPolicy) (g : Zig.Ptr) (io : Zig.Io) (t : Tgt)
    (eager : ConcM Tgt Unit) : (Zig.groupAsyncWithPolicyC policy g io t eager : CM Tgt σ Unit) =
      StateT.lift (RowCall.groupAsync policy g t eager).tree := (RowCall.groupAsync policy g t eager).run_eq
theorem groupConcurrentC_tree (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) :
    (Zig.groupConcurrentC g io t : CM Tgt σ _) = StateT.lift (RowCall.groupConcurrent .available g t).tree :=
  (RowCall.groupConcurrent .available g t).run_eq
theorem groupConcurrentWithPolicyC_tree (policy : Zig.SpawnPolicy) (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) :
    (Zig.groupConcurrentWithPolicyC policy g io t : CM Tgt σ _) =
      StateT.lift (RowCall.groupConcurrent policy g t).tree := (RowCall.groupConcurrent policy g t).run_eq
theorem groupAwaitC_tree (g : Zig.Ptr) (io : Zig.Io) :
    (Zig.groupAwaitC g io : CM Tgt σ _) = StateT.lift (RowCall.groupAwait g).tree := RowCall.run_eq (Tgt := Tgt) (.groupAwait g)
theorem groupCancelC_tree (g : Zig.Ptr) (io : Zig.Io) :
    (Zig.groupCancelC g io : CM Tgt σ Unit) = StateT.lift (RowCall.groupCancel g).tree :=
  RowCall.run_eq (Tgt := Tgt) (.groupCancel g)
theorem checkCancelC_tree (io : Zig.Io) :
    (Zig.checkCancelC io : CM Tgt σ _) = StateT.lift RowCall.checkCancel.tree := RowCall.run_eq (Tgt := Tgt) .checkCancel

attribute [air_sem] spawnC_tree spawnWithPolicyC_tree joinC_tree detachC_tree futexWaitC_tree futexWaitCOf_tree
  futexWaitCancelableC_tree futexWaitCancelableCOf_tree futexWakeC_tree osUnfairLockC_tree osUnfairUnlockC_tree
  osUnfairTryLockC_tree groupAsyncWithPolicyC_tree groupConcurrentC_tree groupConcurrentWithPolicyC_tree
  groupAwaitC_tree groupCancelC_tree checkCancelC_tree

end Cert

end Air2Lean.Sem
