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
