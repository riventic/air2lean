import Air2Lean.CertPacked

/-!
# `@bitCast` of a packed struct in certificates

The interpreter casts through the bits of its two dictionaries (`packedBitCast`), the generated code through those of
the two registered `Zig.Packed` instances. `packedBitCast_via` relates the two from the `PackedVia` of both sides,
whatever the two types are; the lemmas `cast_…` say which text of the translator the generated cast is.
-/

namespace Air2Lean.Sem

open Zig (Result Packed)

namespace Cert

/-- The bits of a value, those of a NaN undetermined. -/
theorem packedBits?_via {E : Type} {d : PackedDict} {i : Packed E d.bits} {enc : E → Value} {dec : Value → E}
    (h : PackedVia d i enc) {g : E → Result (BitVec d.bits)} (hg : ∀ a, @Packed.toBits? E d.bits i a = g a)
    {w : Value} (hw : Encodes enc dec w) : packedBits? d w = g (dec w) := by
  have e : enc (dec w) = w := hw
  clear hw
  generalize dec w = a at e ⊢
  subst e
  rw [← hg]
  simp only [packedBits?, h.ok, ↓reduceIte, Packed.toBits?, Packed.defBits?, h.mask, h.toBits]

/-- A cast from the values of `d₁` to those of `d₂` is the generated cast `g`. -/
theorem packedBitCast_via {A B : Type} {d₁ d₂ : PackedDict} {i₁ : Packed A d₁.bits} {i₂ : Packed B d₂.bits}
    {enc₁ : A → Value} {enc₂ : B → Value} {dec : Value → A} (h₁ : PackedVia d₁ i₁ enc₁) (h₂ : PackedVia d₂ i₂ enc₂)
    (hn : d₁.bits = d₂.bits) {g : A → Result B} (hg : ∀ a, @Packed.bitCast B A d₁.bits d₂.bits i₁ i₂ a hn = g a)
    {w : Value} (hw : Encodes enc₁ dec w) : packedBitCast d₁ d₂ w = enc₂ <$> g (dec w) := by
  rw [← hg]
  simp only [packedBitCast, hn, ↓reduceDIte, Packed.bitCast, map_bind, packedBits?_via h₁ (fun _ => rfl) hw,
    h₂.ofBits]

/-! ## The generated casts -/

variable {A : Type} {n : Nat} [Packed A n]

/-- To an integer: the bits. -/
theorem cast_toInt (h : n = n) (a : A) : Packed.bitCast (BitVec n) a h = Packed.toBits? a := by
  show (Packed.toBits? a >>= fun b => pure b) = _
  exact bind_pure _

/-- The bits of a value without undetermined ones. -/
theorem toBits?_det (hm : ∀ a : A, Packed.mask a = BitVec.allOnes n) (a : A) :
    Packed.toBits? a = pure (Packed.toBits a) := by
  simp only [Packed.toBits?, Packed.defBits?, hm, ↓reduceIte]

theorem cast_toInt_det (hm : ∀ a : A, Packed.mask a = BitVec.allOnes n) (h : n = n) (a : A) :
    Packed.bitCast (BitVec n) a h = pure (Packed.toBits a) := (cast_toInt h a).trans (toBits?_det hm a)

/-- From an integer, or another value without undetermined bits (an enum). -/
theorem cast_ofDet {B : Type} [Packed B n] (hm : ∀ a : A, Packed.mask a = BitVec.allOnes n) (h : n = n) (a : A) :
    Packed.bitCast B a h = Packed.ofBits? (Packed.toBits a) := by
  simp only [Packed.bitCast, toBits?_det hm, pure_bind, BitVec.cast_eq]

end Cert

end Air2Lean.Sem
