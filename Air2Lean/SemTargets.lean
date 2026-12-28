import Air2Lean.SemIndirect

/-!
# Calls through a function pointer: the lookup as a chain, and the functions that it can answer

`Program.fnAt` (`Air2Lean/SemIndirect.lean`) for the proofs about it: the chain of comparisons that the
generated call is, and the bound on its answers, over which a program restricted to some functions is
closed under its calls (`Sem.callsIn`).
-/

namespace Air2Lean

/-- The chain of comparisons that the generated call is (`FCtx.lowerCall`): the first row at the block of
`q`, illegal behaviour for a cut function, and for no row `last`: the environment's function, for an open type,
or illegal behaviour. -/
def fnChain (last : Zig.Result Callee) : List (Nat × Option String) → Zig.Ptr → Zig.Result Callee
  | [], _ => last
  | (b, name) :: rows, q =>
    if q == ⟨some b, 0⟩ then (match name with | some n => pure (.fn n) | none => throw .illegal)
    else fnChain last rows q

/-- What the chain of a call of the type `tn` in `f` ends in; `none`: an open type without a meaning. -/
def Program.fnLast? (p : Program) (f : Func) (tn : String) : Option (Option String) :=
  if f.openFnTys.contains tn then if p.isOpen tn then some (some tn) else none else some none

/-- The rows of a call in `f` through a pointer of the AIR type `ty`, and the open type that the chain ends in,
if it is one. -/
def Program.fnRowsAt (p : Program) (f : Func) (ty : TyId) : Option (List (Nat × Option String) × Option String) :=
  (fnPtrTyName? f.types ty).bind fun tn => do pure (← p.fnTable tn, ← p.fnLast? f tn)

/-- The end of a chain (`fnLast?`). -/
def lastOf : Option String → Zig.Result Callee
  | some tn => pure (.env tn)
  | none => throw .illegal

theorem fnChain_eq (last : Zig.Result Callee) (rows : List (Nat × Option String)) (q : Zig.Ptr) :
    fnChain last rows q = match (if q.off == 0 then q.block else none).bind (List.lookup · rows) with
      | some (some name) => pure (.fn name)
      | some none => throw .illegal
      | none => last := by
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
    {last : Option String} (h : p.fnRowsAt f ty = some (rows, last)) (q : Zig.Ptr) :
    p.fnAt f (some ty) q = fnChain (lastOf last) rows q := by
  unfold Program.fnRowsAt at h
  cases hn : fnPtrTyName? f.types ty with
  | none => simp [hn] at h
  | some tn =>
    cases ht : p.fnTable tn with
    | none => simp [hn, ht] at h
    | some table =>
      cases hl : p.fnLast? f tn with
      | none => simp [hn, ht, hl] at h
      | some l =>
        obtain ⟨rfl, rfl⟩ : table = rows ∧ l = last := by simpa [hn, ht, hl] using h
        simp only [fnChain_eq, Program.fnAt, hn, ht, Option.bind_some, Option.map_some]
        cases (if q.off == 0 then q.block else none).bind (List.lookup · table) with
        | some name => cases name <;> rfl
        | none =>
          unfold Program.fnLast? at hl
          split at hl
          · rename_i ho
            split at hl
            · rename_i hp; cases hl; simp only [ho, hp, ite_true, lastOf]
            · cases hl
          · rename_i ho; cases hl; simp only [ho, Bool.false_eq_true, ite_false, lastOf]

/-- The names that a call through a pointer in `f` can ask an oracle for: the functions of every function type
that `f` has a pointer to, and the open ones of these types. -/
def Program.fnTargets (p : Program) (f : Func) : List String :=
  ((List.range f.types.size).flatMap fun t => match fnPtrTyName? f.types t with
    | some tn => ((p.fnTable tn).getD []).filterMap (·.2) ++ if f.openFnTys.contains tn then [tn] else []
    | none => []).eraseDups

/-- `fnTargets` holds every answer of the lookup. -/
theorem Program.fnAt_mem {p : Program} {f : Func} {ty : Option TyId} {q : Zig.Ptr} {c : Callee}
    (h : (p.fnAt f ty q).run = some (.ok c)) : c.name ∈ p.fnTargets f := by
  unfold Program.fnAt at h
  split at h
  · cases h
  rename_i tn table ht
  obtain ⟨t, rfl⟩ : ∃ t, ty = some t := by cases ty with
    | none => cases ht
    | some t => exact ⟨t, rfl⟩
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at ht
  obtain ⟨tn, hn, table, hrows, rfl, rfl⟩ := ht
  have hlt : t < f.types.size := by
    by_cases hs : t < f.types.size
    · exact hs
    · have : f.types[t]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hs)
      simp [fnPtrTyName?, this] at hn
  refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, List.mem_range.2 hlt, ?_⟩)
  simp only [hn, hrows, Option.getD_some, List.mem_append]
  split at h
  · rename_i name hl
    cases h
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.1 hl
    have hmem : (b, some name) ∈ table := by
      obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.1 hb
      exact h ▸ List.mem_append_right _ (List.mem_cons_self ..)
    exact .inl (List.mem_filterMap.2 ⟨_, hmem, rfl⟩)
  · cases h
  · split at h
    · rename_i ho
      split at h
      · cases h; simp only [ho, ite_true, Callee.name, List.mem_singleton, or_true]
      · cases h
    · cases h

end Air2Lean
