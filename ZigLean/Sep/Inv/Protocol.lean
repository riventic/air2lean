import ZigLean.Conc.Logic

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

/-- **The place at a number**: a loop that a local counts ends at the place `g i`, and its end says that `i` is the number `k`
of the post. (`g` is the rule's argument.) -/
theorem inv_count {g : Nat → γ} {i k : Nat} {G : ThreadId → γ} {m : Mem} (h : P.inv (upd G t (g i)) m) (hk : i = k) :
    P.inv (upd G t (g k)) m := hk ▸ h

end Zig.Conc.Proto
