import Air2Lean.SemIndirect

/-!
# Calls through a function pointer: the lookup as a chain, and the functions that it can answer

`Program.fnAt` (`Air2Lean/SemIndirect.lean`) for the proofs about it: the chain of comparisons that the
generated call is, and the bound on its answers, over which a program restricted to some functions is
closed under its calls (`Sem.callsIn`).
-/

namespace Air2Lean

/-- The chain of comparisons that the generated call is (`FCtx.lowerCall`): the first row at the block of
`q`, and illegal behaviour for a cut function and for no row. -/
def fnChain : List (Nat × Option String) → Zig.Ptr → Zig.Result String
  | [], _ => throw .illegal
  | (b, name) :: rows, q =>
    if q == ⟨some b, 0⟩ then (match name with | some n => pure n | none => throw .illegal) else fnChain rows q

/-- The rows of a call in `f` through a pointer of the AIR type `ty`, if no function outside the program is
behind one. -/
def Program.fnRowsAt (p : Program) (f : Func) (ty : TyId) : Option (List (Nat × Option String)) :=
  (fnPtrTyName? f.types ty).bind fun tn => if f.openFnTys.contains tn then none else p.fnTable tn

theorem fnChain_eq (rows : List (Nat × Option String)) (q : Zig.Ptr) :
    fnChain rows q = match (if q.off == 0 then q.block else none).bind (List.lookup · rows) with
      | some (some name) => pure name
      | _ => throw .illegal := by
  obtain ⟨b, off⟩ := q
  induction rows with
  | nil => cases b <;> by_cases h : off = 0 <;> simp [fnChain, h]
  | cons r rows ih =>
    obtain ⟨b', name⟩ := r
    simp only [fnChain, ih]
    by_cases ho : off = 0
    · subst ho
      cases b with
      | none => simp
      | some b =>
        by_cases hb : b = b'
        · subst hb; cases name <;> simp
        · have : (b == b') = false := by simpa using hb
          simp [List.lookup_cons, hb, this]
    · simp [ho]

/-- A call through a pointer whose type has the rows `rows` is their chain. -/
theorem Program.fnAt_rows {p : Program} {f : Func} {ty : TyId} {rows : List (Nat × Option String)}
    (h : p.fnRowsAt f ty = some rows) (q : Zig.Ptr) : p.fnAt f (some ty) q = fnChain rows q := by
  unfold Program.fnRowsAt at h
  cases hn : fnPtrTyName? f.types ty with
  | none => simp [hn] at h
  | some tn =>
    simp only [hn, Option.bind_some] at h
    cases ho : f.openFnTys.contains tn with
    | true => simp only [ho, ite_true] at h; cases h
    | false =>
      simp only [ho, Bool.false_eq_true, ite_false] at h
      simp only [fnChain_eq, Program.fnAt, hn, h, Option.bind_some, Option.map_some, ho, Bool.false_eq_true, ite_false]
      cases (if q.off == 0 then q.block else none).bind (List.lookup · rows) with
      | none => rfl
      | some name => cases name <;> rfl

/-- The functions that a call through a pointer in `f` can run: those of every function type that `f` has
a pointer to. -/
def Program.fnTargets (p : Program) (f : Func) : List String :=
  ((List.range f.types.size).flatMap fun t =>
    (((fnPtrTyName? f.types t).bind p.fnTable).getD []).filterMap (·.2)).eraseDups

/-- `fnTargets` holds every answer of the lookup. -/
theorem Program.fnAt_mem {p : Program} {f : Func} {ty : Option TyId} {q : Zig.Ptr} {n : String}
    (h : (p.fnAt f ty q).run = some (.ok n)) : n ∈ p.fnTargets f := by
  unfold Program.fnAt at h
  split at h
  · cases h
  rename_i tn table ht
  obtain ⟨t, rfl⟩ : ∃ t, ty = some t := by cases ty with
    | none => cases ht
    | some t => exact ⟨t, rfl⟩
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at ht
  obtain ⟨tn, hn, table, hrows, rfl, rfl⟩ := ht
  split at h
  · rename_i name hl
    cases h
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.1 hl
    have hmem : (b, some n) ∈ table := by
      obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.1 hb
      exact h ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have hlt : t < f.types.size := by
      by_cases hs : t < f.types.size
      · exact hs
      · have : f.types[t]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hs)
        simp [fnPtrTyName?, this] at hn
    refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, List.mem_range.2 hlt, ?_⟩)
    simp only [hn, Option.bind_some, hrows, Option.getD_some]
    exact List.mem_filterMap.2 ⟨_, hmem, rfl⟩
  · cases h
  · split at h <;> cases h

end Air2Lean
