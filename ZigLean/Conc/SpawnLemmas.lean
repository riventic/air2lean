import ZigLean.Conc.Spawn
import ZigLean.Conc.Lemmas

/-! WP rules require every oracle outcome. A failed assignment does not require
`P.init` and cannot use the historical successful-spawn rule. Interference is
accounted for at the choice: preservation is relative to the resumed memory. The
assignment outcome is only required where the caller's budget (`Mem.spawnLimit`) admits
it; every failure outcome is required regardless of the budget. -/

namespace Zig.Conc.Proto

variable {Tgt γ σ α : Type} {P : Proto Tgt γ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- A resource choice followed by a body in the same caller. The invariant is
re-established before the choice; the branch proof sees arbitrary legal interference. -/
theorem WP.assignmentChoice {count : Mem → Nat} {body : Nat → CM Tgt σ α} {s : σ}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c, (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
        P.WP t ((body c).run s) Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((do let c ← Zig.pickC count; body c : CM Tgt σ α).run s) Q G m n := by
  simp only [StateT.run_bind]
  exact WP.bind (WP.pickC h hcost)

/-- A budgeted resource choice among `total ≥ 2` outcomes. The branch proof receives every
outcome `o < total`; the assignment outcome `0` only when the caller's budget admits a child. -/
theorem WP.assignmentChoiceC {total : Nat} (htot : 2 ≤ total) {body : Nat → CM Tgt σ α} {s : σ}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ o, o < total → (o = 0 → ({ m₁ with current := t } : Mem).spawnAdmits = true) →
        P.WP t ((body o).run s) Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((do let c ← Zig.assignmentChoiceC total; body c : CM Tgt σ α).run s) Q G m n := by
  unfold Zig.assignmentChoiceC
  simp only [bind_assoc, StateT.run_bind]
  refine WP.bind (WP.pickC (fun k hk => ?_) hcost)
  obtain ⟨g, hi, hb⟩ := h k hk
  refine ⟨g, hi, fun G₁ m₁ hg hi₁ c hc => ?_⟩
  refine WP.bind (WP.callMC (fun e he => by cases he) fun a m' hr => ?_)
  cases hr
  refine ⟨rfl, ?_⟩
  simp only [StateT.run_pure, pure_bind]
  refine hb G₁ m₁ hg hi₁ _ ?_ ?_
  · unfold assignmentOutcome
    unfold assignmentCount at hc
    split <;> rename_i ha <;> simp only [ha, if_true, if_false, Bool.false_eq_true] at hc <;> omega
  · intro h0
    unfold assignmentOutcome at h0
    split at h0
    · assumption
    · omega

theorem WP.spawnFallibleC {target : Tgt} {s : σ}
    {Q : Except ErrName ThreadId × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c, c < spawnErrors.size + 1 →
        (c = 0 → ({ m₁ with current := t } : Mem).spawnAdmits = true) →
        P.WP t ((spawnOutcomeC c target : CM Tgt σ _).run s)
          Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((spawnWithPolicyC .fallible target : CM Tgt σ _).run s) Q G m n := by
  unfold spawnWithPolicyC
  exact WP.assignmentChoiceC (by decide) h hcost

/-- `Io.Group.async` under either policy: the environment picks the execution
(`SyncOp.asyncChoice`), so every execution must keep the protocol. -/
theorem WP.groupAsyncWithPolicyC [P.ErrnoStable] {policy : SpawnPolicy} {group : Ptr} {io : Io} {target : Tgt}
    {fallback : ConcM Tgt Unit} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c, c < groupAsyncOutcomes →
        P.WP t ((groupAsyncOutcomeC c group io target fallback : CM Tgt σ _).run s)
          Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupAsyncWithPolicyC policy group io target fallback : CM Tgt σ _).run s)
      Q G m n := by
  unfold Zig.groupAsyncWithPolicyC
  simp only [StateT.run_bind, StateT.run_lift]
  refine WP.bind (WP.bind (WP.syncErrno trivial (fun k hk => ?_) hcost))
  obtain ⟨g, hi, hb⟩ := h k hk
  exact ⟨g, hi, fun G₁ m₁ hg hi₁ _ c hc => WP.pure' (hb G₁ m₁ hg hi₁ c hc)⟩

theorem WP.groupConcurrentFallibleC {group : Ptr} {io : Io} {target : Tgt} {s : σ}
    {Q : Except ErrName Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c, c < 2 → (c = 0 → ({ m₁ with current := t } : Mem).spawnAdmits = true) →
        P.WP t ((groupConcurrentOutcomeC c group io target : CM Tgt σ _).run s)
          Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((groupConcurrentWithPolicyC .fallible group io target : CM Tgt σ _).run s)
      Q G m n := by
  unfold groupConcurrentWithPolicyC
  exact WP.assignmentChoiceC (by decide) h hcost

/-- **A failed spawn changes at most the caller's `errno`** (`Mem.changeErrno`): the memory after it
is the resumed one with other bytes in that cell, and no child's ghost value is added. The frame may
include ownership of every captured object and a pending cleanup list, which the change keeps
(`Holds.changeErrno`, `FOwned.changeErrno`). A frame that fixes the value of the cell does not hold
after it (`tests/roadmap/spawn-failure/Errno.lean`). -/
theorem WP.spawnFailureFrame {target : Tgt} {c : Nat} (hc : c ≠ 0) {s : σ}
    {frame : (ThreadId → γ) → Mem → Prop} (hf : frame G m.changeErrno) :
    P.WP t ((spawnOutcomeC c target : CM Tgt σ _).run s)
      (fun result G' m' _ => result = (.error (spawnErrorAt (c - 1)), s) ∧ m' = m.changeErrno ∧
        frame G' m') G m n := by
  simp only [spawnOutcomeC, if_neg hc]
  exact WP.callC (WP.errnoReturn ⟨rfl, rfl, hf⟩)

/-- A failed second assignment executes the caller's cleanup continuation, from the memory after the
failure (`WP.spawnFailureFrame`). In particular, an outstanding first-child join must be proved with
WP.joinC; failure adds neither a new child obligation nor a substitute join. -/
theorem WP.failedSpawnCleanup {target : Tgt} {c : Nat} (hc : c ≠ 0) {s : σ}
    {cleanup : Except ErrName ThreadId → CM Tgt σ α}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t ((cleanup (.error (spawnErrorAt (c - 1)))).run s) Q G m.changeErrno n) :
    P.WP t ((do
      let result ← spawnOutcomeC c target
      cleanup result : CM Tgt σ α).run s) Q G m n := by
  simp only [spawnOutcomeC, if_neg hc, StateT.run_bind]
  exact WP.bind (WP.callC (WP.errnoReturn h))

end Zig.Conc.Proto
