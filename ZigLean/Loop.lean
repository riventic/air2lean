import ZigLean.Basic

/-!
# Reasoning about `Zig.loop`

`loop_spec` turns a loop proof into one proof about a single iteration: an invariant `inv`,
a measure `m` that each repeating iteration makes smaller, and a post-condition `post` on the
exit that ends the loop.

`loopUnroll`/`loop_eq_unroll` serve kernel-run witnesses: `loop` is a `partial_fixpoint`
(`Lean.Order.fix`, through `Classical.choice`), which the kernel never reduces, so a witness
rewrites each loop to its first `n` iterations, which the kernel runs itself
(docs/proof-automation.md, kernel-run witnesses).
-/

namespace Zig

/-- `loop body again` with its first `n` iterations unrolled by structural recursion on `n`, which
the kernel reduces; after them it is `loop` again, so it equals `loop` at every `n`
(`loop_eq_unroll`) and a run longer than `n` iterations stays stuck in the kernel. -/
def loopUnroll {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    {ε : Type} : Nat → m ε → (ε → Bool) → m ε
  | 0, body, again => loop body again
  | n + 1, body, again => do
    let e ← body
    if again e then loopUnroll n body again else pure e

/-- A loop is its unrolling by any number of iterations. -/
theorem loop_eq_unroll {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)]
    [Lean.Order.MonoBind m] {ε : Type} (n : Nat) (body : m ε) (again : ε → Bool) :
    loop body again = loopUnroll n body again := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, loopUnroll, ← ih]

theorem M.loop_run {σ ε : Type} (body : M σ ε) (again : ε → Bool) (s : σ) :
    (loop body again).run s =
      (do let (e, s') ← body.run s
          if again e then (loop body again).run s' else pure (e, s')) := by
  conv => lhs; rw [loop]
  simp only [StateT.run, bind, StateT.bind]
  congr 1
  funext p
  rcases p with ⟨e, s'⟩
  cases again e <;> rfl

theorem loop_spec {σ ε : Type} (body : M σ ε) (again : ε → Bool)
    (inv : σ → Prop) (m : σ → Nat) (post : ε × σ → Prop)
    (step : ∀ s, inv s → ∃ e s', body.run s = pure (e, s') ∧
      (if again e then inv s' ∧ m s' < m s else post (e, s'))) :
    ∀ s, inv s → ∃ r, (loop body again).run s = pure r ∧ post r := by
  intro s
  induction h : m s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    intro hs
    obtain ⟨e, s', hrun, hnext⟩ := step s hs
    rw [M.loop_run, hrun]
    cases ha : again e
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnext
      exact ⟨(e, s'), by simp [ha], hnext⟩
    · simp only [ha, ↓reduceIte] at hnext
      obtain ⟨hinv, hlt⟩ := hnext
      obtain ⟨r, hr, hpost⟩ := ih (m s') (h ▸ hlt) s' rfl hinv
      exact ⟨r, by simp [ha, hr], hpost⟩

/-- A target-specific dispatch loop uses the same iterator as an ordinary AIR loop.
`dispatch` recognizes only this target's exits; the body's selector update belongs to `σ`.
An invariant and decreasing measure must include that selector whenever needed. -/
theorem loop_dispatch_spec {σ ε α : Type} (body : M σ ε) (dispatch : ε → Option α)
    (inv : σ → Prop) (measure : σ → Nat) (post : ε × σ → Prop)
    (step : ∀ s, inv s → ∃ e s', body.run s = pure (e, s') ∧
      (match dispatch e with
       | some _ => inv s' ∧ measure s' < measure s
       | none => post (e, s'))) :
    ∀ s, inv s → ∃ r, (loop body (fun e => (dispatch e).isSome)).run s = pure r ∧ post r := by
  apply loop_spec body (fun e => (dispatch e).isSome) inv measure post
  intro s hs
  obtain ⟨e, s', hrun, hstep⟩ := step s hs
  refine ⟨e, s', hrun, ?_⟩
  cases h : dispatch e <;> simpa [h] using hstep

end Zig
