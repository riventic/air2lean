import Air2Lean.SemStored

/-!
# Coercions in memory in certificates

A `bitcast` of an error union into one with a larger error set, or of an optional, an array or a tuple of such values,
keeps its operand (`Sem.coerces`), and the generated code does too. The semantics asks first whether the
representation of both types is decided (`decidedValueTy`), a loop over a hash set that the kernel does not evaluate.
`decidedIn` is the same walk over lists, which it does; `decided_of` says that it is enough.
-/

namespace Air2Lean.Sem

namespace Cert

/-- Names without an empty and a repeated one, `seen` before them. -/
def namesIn : List String → List String → Bool
  | _, [] => true
  | seen, n :: ns => !n.isEmpty && !seen.contains n && namesIn (n :: seen) ns

/-- The declared names of an error set are valid; any other type passes. -/
def namesOk : Ty → Bool
  | .errorSet (some names) => decide (names.size ≤ 65535) && namesIn [] names.toList
  | _ => true

/-- `decidedValueTy`'s walk, with the visited types in a list. -/
def decidedIn (types : Array Ty) (layouts : Array Layout) : Nat → List TyId → List TyId → Bool
  | 0, _, todo => todo.isEmpty
  | _ + 1, _, [] => true
  | n + 1, seen, x :: rest =>
    if seen.contains x || uninhabitedTy types x then decidedIn types layouts n seen rest
    else match types[x]?, layouts[x]? with
      | some ty, some l => l.size.isSome && l.align.isSome && namesOk ty &&
          decidedIn types layouts n (x :: seen) ((valueChildTys ty).toList ++ rest)
      | _, _ => false

/-- The list `l` has the elements of the set `S`. -/
private def Same {α : Type} [BEq α] [Hashable α] (S : Std.HashSet α) (l : List α) : Prop :=
  ∀ y, S.contains y = l.contains y

private theorem Same.insert {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {S : Std.HashSet α} {l : List α}
    (h : Same S l) (x : α) : Same (S.insert x) (x :: l) := fun y => by
  rw [Std.HashSet.contains_insert, List.contains_cons, h y, BEq.comm]

private theorem same_empty {α : Type} [BEq α] [Hashable α] : Same (∅ : Std.HashSet α) [] := fun y => by simp

private theorem names_loop : ∀ (ns seen : List String) (S : Std.HashSet String),
    Same S seen → namesIn seen ns = true →
    ((do
      let s ← forIn (m := Id) ns ((none : Option Bool), S) fun name s =>
        if (name.isEmpty || s.2.contains name) = true then pure (ForInStep.done (some false, s.2))
        else pure (ForInStep.yield (none, s.2.insert name))
      match s.1 with
      | some r => pure r
      | none => pure true) : Id Bool) = pure true
  | [], _, _, _, _ => rfl
  | n :: ns, seen, S, hS, h => by
    simp only [namesIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.forIn_cons]
    simp only [h.1.1, hS n, h.1.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact names_loop ns (n :: seen) (S.insert n) (hS.insert n) h.2

theorem validNames_of {names : Array String} (h : names.size ≤ 65535) (hn : namesIn [] names.toList = true) :
    validErrorDomainNames names = true := by
  simp only [validErrorDomainNames, ← Array.forIn_toList, show ¬ names.size > 65535 by omega, ↓reduceIte]
  refine Eq.trans (congrArg Id.run (bind_congr fun s => ?_))
    (congrArg Id.run (names_loop names.toList [] ∅ same_empty hn))
  cases s.1 <;> rfl

private theorem decided_loop {types : Array Ty} {layouts : Array Layout} :
    ∀ (is : List Nat) (seen todo : List TyId) (S : Std.HashSet TyId), Same S seen →
      decidedIn types layouts is.length seen todo = true →
    ((do
      let s ← forIn (m := Id) is ((none : Option Bool), S, todo) fun _ s =>
        match s.2.2 with
        | x :: rest =>
          if (s.2.1.contains x || uninhabitedTy types x) = true then pure (ForInStep.yield (none, s.2.1, rest))
          else match (types[x]?, layouts[x]?) with
            | (some ty, some l) =>
              if (l.size.isSome && l.align.isSome) = true then
                match ty with
                | .errorSet (some names) =>
                  if validErrorDomainNames names = true then
                    pure (ForInStep.yield (none, s.2.1.insert x, (valueChildTys ty).toList ++ rest))
                  else pure (ForInStep.done (some false, s.2.1.insert x, rest))
                | _ => pure (ForInStep.yield (none, s.2.1.insert x, (valueChildTys ty).toList ++ rest))
              else pure (ForInStep.done (some false, s.2.1.insert x, rest))
            | _ => pure (ForInStep.done (some false, s.2.1.insert x, rest))
        | _ => pure (ForInStep.done (some true, s.2.1, s.2.2))
      match s.1 with
      | some r => pure r
      | none => pure s.2.2.isEmpty) : Id Bool) = pure true
  | [], _, _, _, _, h => congrArg pure h
  | _ :: _, _, [], _, _, _ => rfl
  | _ :: is, seen, x :: rest, S, hS, h => by
    rw [List.length_cons, decidedIn] at h
    rw [List.forIn_cons]
    simp only [hS x]
    split at h
    · next hx =>
      simp only [hx, ↓reduceIte, pure_bind]
      exact decided_loop is seen rest S hS h
    · next hx =>
      split at h
      · next ty l hT hL =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        have ih := decided_loop is (x :: seen) ((valueChildTys ty).toList ++ rest) (S.insert x) (hS.insert x) h4
        simp only [hx, hT, hL, h1, h2, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        split
        · next names =>
          simp only [namesOk, Bool.and_eq_true, decide_eq_true_eq] at h3
          simp only [validNames_of h3.1 h3.2, ↓reduceIte, pure_bind]
          exact ih
        · simp only [pure_bind]
          exact ih
      · cases h

theorem decided_of {types : Array Ty} {layouts : Array Layout} {t : TyId} {k : Nat}
    (h : decidedIn types layouts k [] [t] = true) : decidedValueTy types layouts t k = true := by
  simp only [decidedValueTy, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine Eq.trans (congrArg Id.run (bind_congr fun s => ?_))
    (congrArg Id.run (decided_loop (List.range' 0 ((k - 0 + 1 - 1) / 1)) [] [t] ∅ same_empty (by simpa using h)))
  cases s.1 <;> rfl

/-- `Sem.coerces` with `decidedIn` for its test of the two types. -/
def coercesBy (f : Func) (s t : TyId) : Bool :=
  (match f.types[s]? with
    | some (.errorUnion ..) | some (.array ..) | some (.tuple _) => true
    | some (.optional c) => !(f.types[c]? matches some (.ptr ..))
    | some (.ptr ..) => (f.layouts[s]?).any fun l => l.hostSize != 0 && !l.isLanePtr && l.vectorIndexExported
    | _ => false) &&
  (s != t && decidedIn f.types f.layouts 4096 [] [s] && decidedIn f.types f.layouts 4096 [] [t] &&
    coercesIn f.noBody (f.types.size + 1) s t)

/-- A coercion, for the operand's type `x` as a step finds it. -/
theorem coerces_of {f : Func} {s t x : TyId} (h : coercesBy f s t = true) (hx : x = s) : coerces f x t = true := by
  subst hx
  simp only [coercesBy, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
  simp only [coerces, Bool.and_eq_true]
  exact ⟨h1, ⟨⟨h2, decided_of h3⟩, decided_of h4⟩, h5⟩

end Cert

end Air2Lean.Sem
