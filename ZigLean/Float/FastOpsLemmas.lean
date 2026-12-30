import ZigLean.Float.FastLemmas
import ZigLean.Float.FastOps

/-!
# The picks of fast-math operations are the permitted results (F03)

The proofs about `FastOps.lean`. Proof-only: the runtime root does not reach this module
(`assurance/runtime-root.json`).
-/

namespace Zig

variable {fmt : FloatFmt}

namespace FExpr

theorem pick_zero (e : FExpr fmt) : e.pick 0 = e.eval := by simp [pick]

theorem pick_permitted {e : FExpr fmt} (h : e.Fits) (w : BitVec fmt.width) : e.Permitted (e.pick w) := by
  unfold pick
  dsimp only
  split
  · next hw => exact hw.2
  · exact permitted_eval h

/-- Every permitted result is a pick. -/
theorem exists_pick {e : FExpr fmt} {r : Float fmt} (h : e.Permitted r) : ∃ w, e.pick w = r := by
  refine ⟨e.eval.bits ^^^ r.bits, ?_⟩
  unfold pick
  have hr : (⟨e.eval.bits ^^^ (e.eval.bits ^^^ r.bits)⟩ : Float fmt) = r := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  simp only [hr]
  split
  · rfl
  · next hn =>
    have hw : e.eval.bits ^^^ r.bits = 0 := Decidable.byContradiction fun hw => hn ⟨hw, h⟩
    exact congrArg Float.mk (BitVec.xor_eq_zero_iff.mp hw)

end FExpr

private theorem foldl_least {op : Float fmt → Float fmt → Float fmt} {R : Rat → Rat → Prop}
    (hop : ∀ {x y : Float fmt} {a b : Rat}, x.toRat? = some a → y.toRat? = some b →
      ∃ c, (op x y).toRat? = some c ∧ R c a ∧ R c b ∧ (c = a ∨ c = b)) (hrefl : ∀ a, R a a)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {xs : List (Float fmt)} {x : Float fmt} {a : Rat}, x.toRat? = some a →
      (∀ y ∈ xs, ∃ b, y.toRat? = some b) → ∃ m, (xs.foldl op x).toRat? = some m ∧
        ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ R m b
  | [], x, a, hx, _ => ⟨a, hx, fun y hy => by
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨a, hx, hrefl a⟩⟩
  | y :: xs, x, a, hx, h => by
    obtain ⟨b, hy⟩ := h y (List.mem_cons_self ..)
    obtain ⟨c, hc, h1, h2, -⟩ := hop hx hy
    obtain ⟨m, hm, hall⟩ := foldl_least hop hrefl htrans hc fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨m, hm, fun z hz => ?_⟩
    obtain ⟨c', hc', hmc⟩ := hall _ (List.mem_cons_self ..)
    rw [hc] at hc'
    cases hc'
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨a, hx, htrans hmc h1⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨b, hy, htrans hmc h2⟩
      · exact hall z (List.mem_cons_of_mem _ hz)

/-- The value of a minimum over finite lanes is a lower bound of all of them. -/
theorem Float.foldl_min_least {x : Float fmt} {xs : List (Float fmt)}
    (h : ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b) : ∃ m, (xs.foldl Float.min x).toRat? = some m ∧
      ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ m ≤ b := by
  obtain ⟨a, hx⟩ := h x (List.mem_cons_self ..)
  refine foldl_least (fun hx hy => ⟨_, toRat?_min hx hy, ?_⟩) (fun _ => Rat.le_refl) Rat.le_trans hx
    fun y hy => h y (List.mem_cons_of_mem _ hy)
  grind

/-- The value of a maximum over finite lanes is an upper bound of all of them. -/
theorem Float.foldl_max_greatest {x : Float fmt} {xs : List (Float fmt)}
    (h : ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b) : ∃ m, (xs.foldl Float.max x).toRat? = some m ∧
      ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ b ≤ m := by
  obtain ⟨a, hx⟩ := h x (List.mem_cons_self ..)
  refine foldl_least (R := fun a b => b ≤ a) (fun hx hy => ⟨_, toRat?_max hx hy, ?_⟩) (fun _ => Rat.le_refl)
    (fun h h' => Rat.le_trans h' h) hx fun y hy => h y (List.mem_cons_of_mem _ hy)
  grind

theorem Float.fastFit_ok {e : FExpr fmt} (h : e.Fits) : Float.fastFit e = pure e := by
  simp [Float.fastFit, h]

/-- A NaN or infinite operand is `.illegal`. -/
theorem Float.fastFit_of_not_finite {e : FExpr fmt} (h : e.finite = false) :
    Float.fastFit e = throw .illegal := by simp [Float.fastFit, FExpr.Fits, h]

theorem Float.fastObserve_run (e : FExpr fmt) (m : Mem) :
    (Float.fastObserve e).run m = pure
      (e.pick ((m.arbitrary.getD (m.arbitraryNext + 1) 0 ++ m.arbitrary.getD m.arbitraryNext 0).setWidth
        fmt.width), { m with arbitraryNext := m.arbitraryNext + 2 }) := rfl

/-- **The strict oracle.** Without words a use sees the strict IEEE result. -/
theorem Float.fastObserve_strict (e : FExpr fmt) (m : Mem) (h : m.arbitrary = #[]) :
    (Float.fastObserve e).run m = pure (e.eval, { m with arbitraryNext := m.arbitraryNext + 2 }) := by
  rw [Float.fastObserve_run, h, ← e.pick_zero]
  simp

/-- **Every permitted result is a run**, from every memory, for some words of the oracle. -/
theorem Float.fastObserve_complete {e : FExpr fmt} {r : Float fmt} (h : e.Permitted r) (m : Mem) :
    ∃ ws, (Float.fastObserve e).run { m with arbitrary := ws } =
      pure (r, { m with arbitrary := ws, arbitraryNext := m.arbitraryNext + 2 }) := by
  obtain ⟨w, rfl⟩ := FExpr.exists_pick h
  refine ⟨((Array.replicate m.arbitraryNext 0).push (w.setWidth 64)).push ((w >>> 64).setWidth 64), ?_⟩
  rw [Float.fastObserve_run]
  have hw : (((w >>> 64).setWidth 64 : BitVec 64) ++ (w.setWidth 64 : BitVec 64)).setWidth fmt.width = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : fmt.width ≤ 128 := by cases fmt <;> decide
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, hi, decide_true,
      Bool.true_and]
    split
    · next h => simp [h]
    · next h => simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  have h0 : (((Array.replicate m.arbitraryNext (0 : BitVec 64)).push (w.setWidth 64)).push
      ((w >>> 64).setWidth 64)).getD m.arbitraryNext 0 = w.setWidth 64 := by
    simp [Array.getElem?_push, Array.getElem_push]
  have h1 : (((Array.replicate m.arbitraryNext (0 : BitVec 64)).push (w.setWidth 64)).push
      ((w >>> 64).setWidth 64)).getD (m.arbitraryNext + 1) 0 = (w >>> 64).setWidth 64 := by
    simp [Array.getElem_push]
  dsimp only
  rw [h0, h1, hw]

end Zig
