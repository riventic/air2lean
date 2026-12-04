import Air2Lean.SemDrop
import Air2Lean.SemUb

/-!
# An item pointer and its `load` against the item read (`itemReads`)

`Raw.itemReads` folds `%x = ptr_elem_ptr(p, i)` and the `load(%x)` directly after it into
`ptr_elem_val(p, i)`. This module states the step once, for every function, environment and
memory: the pair before the fold is below the item read after it in the relation that admits
illegal behaviour before (`UbM`, `SemUb`). It is not an equality: the pair forms the item pointer
(`Zig.ptrProject`, `.illegal` for a base outside its block) and the item read does not
(`tests/roadmap/air-semantics/CanonDrop.lean`, `itemReads_adjacent_not_preserved`).

The hypotheses are the step's side conditions, all static facts of the function's types: the
base is a pointer (not a slice), the item pointer's type is a plain pointer whose pointee has the
size of the loaded type, and its alignment is the item's behind the base (`Sem.itemLayout`).
`Raw.itemReads` checks none of them, so a binding of the rewrite must.

This is the per-pattern part; the body simulation that carries it through a function is not in
this module.
-/

namespace Air2Lean.Sem

open Zig

/-- A result that never panics is stuck or a value. -/
theorem result_cases {α : Type} {x : Result α} (h : x.run = none ∨ ∃ a, x.run = some (.ok a)) :
    x = stuck ∨ ∃ a, x = pure a := by
  rcases h with h | ⟨a, h⟩
  · exact .inl (ExceptT.ext h)
  · exact .inr ⟨a, ExceptT.ext h⟩

theorem stuck_bind {α β : Type} (k : α → Result β) : (stuck : Result α) >>= k = stuck := rfl

theorem lift_pure_bind {α β : Type} (a : α) (K : α → MemM β) :
    (StateT.lift (pure a : Result α) : MemM α) >>= K = K a := rfl

/-- A pointer operand of a type with alignment `a` is stuck or a pointer with that alignment. -/
theorem ptrOperand_cases (f : Func) (env : Env) (v : Val) {t : TyId} {a : Nat}
    (ht : operandTy env v = some t) (ha : ptrAlignOf f t = some a) :
    ptrOperand f env v = stuck ∨ ∃ q, ptrOperand f env v = pure (q, a) := by
  simp only [ptrOperand, ht, ha]
  rcases result_cases (Drop.operand_run f env v) with h | ⟨w, h⟩
  · left; rw [h, stuck_bind]
  · rw [h, pure_bind]
    cases f.plainPtr t <;> cases w <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- Forming a pointer and continuing is below continuing with the projected pointer: the
formation only adds illegal behaviour. -/
theorem ptrProject_ub {β : Type} (q : Zig.Ptr) (g : Zig.Ptr → Zig.Ptr) (K : Zig.Ptr → MemM β) :
    UbM (Zig.ptrProject q g >>= K) (K (g q)) := by
  intro m
  show UbOut ((Zig.ptrProject q g >>= K).run m).run ((K (g q)).run m).run
  rw [StateT.run_bind]
  by_cases h : g q = q ∨ ((g q).block = q.block ∧ m.inBounds q ∧ m.inBounds (g q))
  · have hrun : (Zig.ptrProject q g).run m = pure (g q, m) := by
      simp only [Zig.ptrProject, StateT.run, h, ↓reduceIte]
    rw [hrun, pure_bind]
    exact UbOut.refl _
  · have hrun : (Zig.ptrProject q g).run m = throw .illegal := by
      simp only [Zig.ptrProject, StateT.run, h, ↓reduceIte]
    rw [hrun]
    exact .inr (.inl rfl)

theorem itemLayout_eq (f : Func) {t : TyId} {size al : Nat} (a : Nat)
    (h : layoutOf f t = some (size, al)) : itemLayout f t a = some (size, Nat.min a al) := by
  simp only [itemLayout, h]
  rfl

/-- The `load` of an item pointer that the environment binds at its own type. -/
theorem load_set (f : Func) (env : Env) (x u : InstId) (tx tu : TyId) (q : Zig.Ptr) {a : Nat}
    (hp : f.plainPtr tx = true) (hax : ptrAlignOf f tx = some a) :
    evalMem f (env.set x tx (.ptr q)) ⟨u, tu, .load (.inst x)⟩ = loadAs f tu q a := by
  have hop : ptrOperand f (env.set x tx (.ptr q)) (.inst x) = pure (q, a) := by
    simp only [ptrOperand, operandTy, Env.set, ↓reduceIte, Option.map_some, hp, hax, operand]
    rfl
  simp only [evalMem, hop]
  rfl

/-- `%x = ptr_elem_ptr(p, idx)` then `load(%x)`, against `ptr_elem_val(p, idx)`, for a pointer
base: the pair is stuck, illegal, or the item read. -/
theorem itemRead_ptr_ub (f : Func) (env : Env) (x u : InstId) (tx tu t : TyId) (p idx : Val)
    {size a al₁ al₂ : Nat} (ht : operandTy env p = some t) (hslice : f.plainSlice t = false)
    (ha : ptrAlignOf f t = some a) (hp : f.plainPtr tx = true)
    (hsz : (pointee? f tx).bind (layoutOf f) = some (size, al₁))
    (hlay : layoutOf f tu = some (size, al₂)) (hax : ptrAlignOf f tx = some (Nat.min a al₂)) :
    UbM (evalMem f env ⟨x, tx, .elemPtr p idx⟩ >>= fun v =>
          evalMem f (env.set x tx v) ⟨u, tu, .load (.inst x)⟩)
      (evalMem f env ⟨u, tu, .ptrElemVal p idx⟩) := by
  simp only [evalMem, itemBase, ht, hslice, hsz, hp, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some, bind_assoc, pure_bind]
  rcases result_cases (Drop.indexOperand_run f env idx) with hk | ⟨k, hk⟩
  · rw [hk]
    exact UbM.absorb (fun _ => .inl rfl) _ _
  · rcases ptrOperand_cases f env p ht ha with hq | ⟨q, hq⟩
    · rw [hk, hq]
      simp only [lift_pure_bind]
      exact UbM.absorb (fun _ => .inl rfl) _ _
    · rw [hk, hq]
      simp only [lift_pure_bind, itemLayout_eq f a hlay]
      refine UbM.bind_right fun _ => ?_
      refine UbM.trans (ptrProject_ub q _ _) ?_
      show UbM (evalMem f (env.set x tx (.ptr (q.elem size k))) ⟨u, tu, .load (.inst x)⟩) _
      rw [load_set f env x u tx tu _ hp hax]
      exact UbM.refl _

/-- A slice operand of a type with alignment `a` is stuck or a slice with that alignment. -/
theorem sliceOperand_cases (f : Func) (env : Env) (v : Val) {t : TyId} {a : Nat}
    (ht : operandTy env v = some t) (ha : ptrAlignOf f t = some a) :
    sliceOperand f env v = stuck ∨ ∃ s, sliceOperand f env v = pure (s, a) := by
  simp only [sliceOperand, ht, ha]
  rcases result_cases (Drop.operand_run f env v) with h | ⟨w, h⟩
  · left; rw [h, stuck_bind]
  · rw [h, pure_bind]
    cases f.plainSlice t <;> cases w <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- `%x = slice_elem_ptr(s, idx)` then `load(%x)`, against `slice_elem_val(s, idx)`: the pair is
stuck, illegal, or the item read. -/
theorem itemRead_slice_ub (f : Func) (env : Env) (x u : InstId) (tx tu t : TyId) (s idx : Val)
    {size a al₁ al₂ : Nat} (ht : operandTy env s = some t) (hslice : f.plainSlice t = true)
    (ha : ptrAlignOf f t = some a) (hp : f.plainPtr tx = true)
    (hsz : (pointee? f tx).bind (layoutOf f) = some (size, al₁))
    (hlay : layoutOf f tu = some (size, al₂)) (hax : ptrAlignOf f tx = some (Nat.min a al₂)) :
    UbM (evalMem f env ⟨x, tx, .elemPtr s idx⟩ >>= fun v =>
          evalMem f (env.set x tx v) ⟨u, tu, .load (.inst x)⟩)
      (evalMem f env ⟨u, tu, .sliceElemVal s idx⟩) := by
  simp only [evalMem, itemBase, ht, hslice, hsz, hp, ↓reduceIte, bind_assoc, pure_bind]
  rcases result_cases (Drop.indexOperand_run f env idx) with hk | ⟨k, hk⟩
  · rw [hk]
    exact UbM.absorb (fun _ => .inl rfl) _ _
  · rcases sliceOperand_cases f env s ht ha with hq | ⟨q, hq⟩
    · rw [hk, hq]
      simp only [lift_pure_bind]
      exact UbM.absorb (fun _ => .inl rfl) _ _
    · rw [hk, hq]
      simp only [lift_pure_bind, itemLayout_eq f a hlay]
      refine UbM.bind_right fun _ => ?_
      refine UbM.trans (ptrProject_ub q.ptr _ _) ?_
      show UbM (evalMem f (env.set x tx (.ptr (q.ptr.elem size k))) ⟨u, tu, .load (.inst x)⟩) _
      rw [load_set f env x u tx tu _ hp hax]
      exact UbM.refl _

end Air2Lean.Sem
