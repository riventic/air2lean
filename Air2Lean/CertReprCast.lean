import Air2Lean.SemStored

/-!
# Casts of a value's bytes in certificates

Up to Zig 0.16 a `@bitCast` with an array, a vector or an `extern` struct on a side reinterprets the bytes in memory
(`Sem.reprCast`). The interpreter encodes and decodes through its dictionaries of the two types, the generated code
through the registered or named ones (`Zig.reprCast`). `reprCast_via` relates the two from `Stored` of both types,
whatever the two types, the byte order and the width of a pointer are.
-/

namespace Air2Lean.Sem

namespace Cert

variable {f : Func} {s t : TyId} {α β : Type} {enc₁ : α → Value} {dec : Value → α} {enc₂ : β → Value}
  {e₁ : Zig.Enc α} {e₂ : Zig.Enc β}

/-- Is the dictionary of `t` in a representation cast the one in memory? Not that of a pointer, an optional or an error,
at any depth. -/
def reprSame (f : Func) : Nat → TyId → Bool
  | 0, _ => true
  | n + 1, t =>
    match f.types[t]? with
    | some (.ptr ..) | some (.errorSet _) | some (.optional _) | some (.errorUnion ..) => false
    | some (.union _ _ (some tag) fields) =>
      reprSame f n tag && (unionParts f fields).all fun p => reprSame f n p.1.2
    | some (.array _ c _) => reprSame f n c
    | some (.struct _ layout fields) =>
      if layout == "auto" then fields.toList.all fun ft => reprSame f n ft.2 else sliceFree f (n + 1) t
    | some (.tuple fields) => fields.toList.all (reprSame f n)
    | _ => sliceFree f (n + 1) t

private theorem mapM_congr {A B : Type} {g h : A → Option B} :
    ∀ {l : List A}, (∀ a ∈ l, g a = h a) → l.mapM g = l.mapM h
  | [], _ => rfl
  | a :: l, H => by
    rw [List.mapM_cons, List.mapM_cons, H a (List.mem_cons_self ..),
      mapM_congr fun b hb => H b (List.mem_cons_of_mem _ hb)]

theorem reprEncOf_same {f : Func} : ∀ (n : Nat) (t : TyId), reprSame f n t = true → reprEncOf f n t = encOf f n t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    have ih := reprEncOf_same (f := f) n
    rw [reprSame] at h
    rw [reprEncOf]
    split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · next tag fields hT =>
      rw [Bool.and_eq_true] at h
      simp only [hT, encOf]
      rw [ih tag h.1, mapM_congr fun a ha => by rw [ih a.1.2 (List.all_eq_true.1 h.2 a ha)]]
    · next c _ hT => simp only [hT, encOf, ih c h]
    · next layout fields hT =>
      split at h
      · next hl =>
        have hp : (layout == "packed") = false := by rw [eq_of_beq hl]; decide
        simp only [hT, encOf, hl, hp, ↓reduceIte, Bool.false_eq_true]
        rw [mapM_congr fun a ha => ih a.2 (List.all_eq_true.1 h a ha)]
      · next hl => simp only [hT, hl, h, ↓reduceIte, Bool.false_eq_true]
    · next fields hT =>
      simp only [hT, encOf]
      rw [mapM_congr fun a ha => ih a (List.all_eq_true.1 h a ha)]
    · next h1 h2 h3 h4 h5 h6 h7 h8 =>
      split
      · next hT => exact (h1 _ _ _ hT).elim
      · next hT => exact (h2 _ hT).elim
      · next hT => exact (h3 _ hT).elim
      · next hT => exact (h4 _ _ hT).elim
      · next hT => exact (h6 _ _ _ hT).elim
      · next hT => exact (h7 _ _ _ hT).elim
      · next hT => exact (h8 _ hT).elim
      · next hT => exact (h5 _ _ _ _ hT).elim
      · rw [ite_eq_left h]

/-- `hs`, `ht`: the dictionaries of the two types in a cast are those in memory (a type without an optional or an error
in it, `Sem.reprEncOf`). -/
theorem reprCast_via (hd : hasDicts f = true) (h₁ : Stored f.noBody (f.types.size + 1) s enc₁ e₁)
    (h₂ : Stored f.noBody (f.types.size + 1) t enc₂ e₂)
    (hs : reprEncOf f.noBody (f.types.size + 1) s = encOf f.noBody (f.types.size + 1) s)
    (ht : reprEncOf f.noBody (f.types.size + 1) t = encOf f.noBody (f.types.size + 1) t)
    (hv : Typed f (f.types.size + 1) s enc₁ dec) {w : Value} (hw : Encodes enc₁ dec w) :
    reprCast f s t w = enc₂ <$> @Zig.reprCast β α e₁ e₂ (dec w) := by
  obtain ⟨d₁, hd₁, v₁⟩ := h₁
  obtain ⟨d₂, hd₂, v₂⟩ := h₂
  have hw : enc₁ (dec w) = w := hw
  have ok : valOkIn f.noBody (f.types.size + 1) s w = true := (valOkIn_noBody ..).trans (hv.ok_of hw)
  have he := v₁.encode (dec w) (by rw [hw]; exact ok)
  rw [hw] at he
  simp only [reprCast, reprEnc?, hd, ↓reduceIte, hs, ht, hd₁, hd₂, ok, Zig.reprCast, v₂.decode, v₂.size, he]

end Cert

end Air2Lean.Sem
