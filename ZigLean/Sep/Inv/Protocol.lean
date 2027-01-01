import ZigLean.Sep.Thread.ThreadCall

/-!
# Loops over the shared state of a protocol (P09, `docs/invariant-synthesis.md`)

The loop rule for the invariants of `Air2Lean/InvGenProtocol.lean`: a loop of a thread's run in a
protocol (`Proto.WP`) whose every repeat passes a stop. The rule has no exit post: the post `Q` is the
goal's own, which for a loop inside a function is the run of the rest of the function. So a walk of the
function needs the loop's invariant only, and what the thread learned in its last iteration (`ready` was
true) reaches the code after the loop as it is.
-/

namespace Zig.Conc.Proto

variable {Tgt γ σ ε : Type} {P : Proto Tgt γ} {t : ThreadId}

/-- **A loop each of whose repeats passes a stop** (`WP.loop` with no measure but the depth), with the
goal's post at its exits. -/
theorem WP.loop_on (body : CM Tgt σ ε) (again : ε → Bool)
    (inv : σ → (ThreadId → γ) → Mem → Nat → Prop)
    {Q : ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (step : ∀ s G m n, inv s G m n → P.WP t (body.run s) (fun r G' m' d =>
      if again r.1 then inv r.2 G' m' d ∧ d < n else Q r G' m' d) G m n)
    {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat} (h : inv s G m n) :
    P.WP t ((Zig.loop body again).run s) Q G m n :=
  WP.loop body again inv (fun _ => 0) Q
    (fun s G m n hi => WP.mono (fun r G' m' d hq => by
      cases ha : again r.1
      · simpa [ha] using hq
      · simp only [ha, ↓reduceIte] at hq ⊢
        exact ⟨hq.1, .inl hq.2⟩) (step s G m n hi)) s G m n h

/-- **A loop with a bound on the stops left** (`WP.loop_on`): at its exits no more stops are left than at its entry. A function
whose post bounds them needs no such bound in the invariant. -/
theorem WP.loop_within (body : CM Tgt σ ε) (again : ε → Bool)
    (inv : σ → (ThreadId → γ) → Mem → Nat → Prop)
    {Q : ε × σ → (ThreadId → γ) → Mem → Nat → Prop} {s₀ : σ} {G₀ : ThreadId → γ} {m₀ : Mem} {n₀ : Nat}
    (step : ∀ s G m n, inv s G m n → P.WP t (body.run s) (fun r G' m' d =>
      if again r.1 then inv r.2 G' m' d ∧ d < n else d ≤ n₀ → Q r G' m' d) G m n)
    (h : inv s₀ G₀ m₀ n₀) :
    P.WP t ((Zig.loop body again).run s₀) Q G₀ m₀ n₀ :=
  WP.mono (fun _ _ _ _ hq => hq.2 hq.1)
    (WP.depth (WP.loop_on (Q := fun r G' m' d => d ≤ n₀ → Q r G' m' d) body again inv step h))

/-- **A loop that passes no stop** (`WP.loop` with a measure), as one before the protocol starts, with the goal's post at its
exits. -/
theorem WP.loop_meas (body : CM Tgt σ ε) (again : ε → Bool)
    (inv : σ → (ThreadId → γ) → Mem → Nat → Prop) (meas : σ → Nat)
    {Q : ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (step : ∀ s G m n, inv s G m n → P.WP t (body.run s) (fun r G' m' d =>
      if again r.1 then inv r.2 G' m' d ∧ d ≤ n ∧ meas r.2 < meas s else Q r G' m' d) G m n)
    {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat} (h : inv s G m n) :
    P.WP t ((Zig.loop body again).run s) Q G m n :=
  WP.loop body again inv meas Q
    (fun s G m n hi => WP.mono (fun r G' m' d hq => by
      cases ha : again r.1
      · simpa [ha] using hq
      · simp only [ha, ↓reduceIte] at hq ⊢
        exact ⟨hq.1, (Nat.lt_or_eq_of_le hq.2.1).imp_right (⟨·, hq.2.2⟩)⟩) (step s G m n hi)) s G m n h

/-- **A loop that a local counts** (`WP.loop_on`): its exits are at the place `g i`, where `i` is what the local counts, and the
code after the loop goes on from the place `g k` of the number `k` at which the loop ends. (`g` and `k` are the rule's
arguments.) -/
theorem WP.loop_count {g : Nat → γ} (k : Nat) (body : CM Tgt σ ε) (again : ε → Bool)
    (inv : σ → (ThreadId → γ) → Mem → Nat → Prop)
    {Q : ε × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (step : ∀ s G m n, inv s G m n → P.WP t (body.run s) (fun r G' m' d =>
      if again r.1 then inv r.2 G' m' d ∧ d < n
      else ∃ i, P.inv (upd G' t (g i)) m' ∧ i = k ∧ (P.inv (upd G' t (g k)) m' → Q r G' m' d)) G m n)
    {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat} (h : inv s G m n) :
    P.WP t ((Zig.loop body again).run s) Q G m n :=
  WP.loop_on body again inv (fun s G m n hi => WP.mono (fun r G' m' d hq => by
    cases ha : again r.1
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      obtain ⟨i, hi, rfl, hq⟩ := hq
      exact hq hi
    · simpa [ha] using hq) (step s G m n hi)) h

end Zig.Conc.Proto
