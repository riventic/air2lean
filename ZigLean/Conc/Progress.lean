import ZigLean.Conc.Logic
import ZigLean.Sep.Fsym.AutoAttr

/-!
# Source progress hints

The spin hint (the `pause`/`isb` instruction of `std.atomic.spinLoopHint`) exposes a
scheduling opportunity. It adds no happens-before edge, memory fence, time observation, or
fairness premise. `std.Thread.yield` is translated from its std code down to `sched_yield`
(OSY-01, `ZigLean/Os/Thread.lean`), which is the same kind of scheduling opportunity.
-/

namespace Zig

/-- A spin hint permits another ready thread to run, including choosing this thread again. -/
def spinLoopHint {Tgt : Type} : ConcM Tgt Unit := ConcM.sync .yield

/-- Body-monad form used by generated code. -/
def spinLoopHintC {Tgt σ : Type} : CM Tgt σ Unit := StateT.lift spinLoopHint

/-- The hint retains the no-result outcome at depth zero. -/
theorem spinLoopHint_zero {Tgt : Type} (m : Mem) :
    spinLoopHint (Tgt := Tgt) 0 m = .leaf none := rfl

namespace Conc.Proto.WP

variable {Tgt γ : Type} {P : Conc.Proto Tgt γ} {t : ThreadId}
  {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- Safety rule: establish the invariant at the hint, then prove the continuation from every
interference state satisfying it. In a protocol that counts turns the stop is charged
(`Proto.Charged`); without a turn cost this makes no claim that the continuation will run. -/
@[fsym] theorem spinLoopHint_charged {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (Conc.upd G t g) m ∧
      P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k) :
    P.WP t (Zig.spinLoopHint : ConcM Tgt Unit) Q G m n :=
  syncC fun k hk => let ⟨g, hi, hch, hc⟩ := h k hk
    ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- `spinLoopHint_charged` in the body monad (`spinLoopHintC`, as generated code calls it): a stop
of `fsym`'s `WP` walk, as `WP.joinC`. -/
@[fsym] theorem spinLoopHintC_charged {σ : Type} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (Conc.upd G t g) m ∧
      P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k) :
    P.WP t ((Zig.spinLoopHintC : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t (Zig.spinLoopHint >>= fun a => pure (a, s)) Q G m n
  exact bind (spinLoopHint_charged fun k hk => let ⟨g, hi, hch, hc⟩ := h k hk
    ⟨g, hi, hch, fun G₁ m₁ hg hi₁ => pure' (hc G₁ m₁ hg hi₁)⟩)

/-- `spinLoopHint_charged` without a turn cost. -/
@[fsym] theorem spinLoopHint {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (Conc.upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Zig.spinLoopHint : ConcM Tgt Unit) Q G m n :=
  spinLoopHint_charged (Charged.free hcost h)

/-- `spinLoopHintC_charged` without a turn cost. -/
@[fsym] theorem spinLoopHintC {σ : Type} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (Conc.upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.spinLoopHintC : CM Tgt σ Unit).run s) Q G m n :=
  spinLoopHintC_charged (Charged.free hcost h)

end Conc.Proto.WP
end Zig
