import Air2Lean.SemStruct

/-!
# `==` of optionals in certificates

The interpreter compares two optionals that are no pointers by their values (`plainEq`), the generated code by the
equality of `Option`. A law per payload type says that the first decides the second (`PayloadEq`); the certificate
puts the laws of a type together along its nesting (`Certificate.optEqFacts`).
-/

namespace Air2Lean.Sem

/-- The arms of `evalMem`'s and `evalPure`'s comparison at an optional: it is no pointer, `bool` or float. -/
theorem cmpPtr_ofOpt {α motive : Type} (g : α → Value) (o : Option α) (ptr : Zig.Ptr → motive) (other : Value → motive) :
    ptrOf?.match_1 (motive := fun _ => motive) (Value.ofOpt g o) ptr other = other (Value.ofOpt g o) := by
  cases o <;> rfl

theorem cmpPure_ofOpt {α motive : Type} (g : α → Value) (o : Option α) (bool : Bool → motive)
    (float : (v : Value) → (fmt : Zig.FloatFmt) → (x : Zig.Float fmt) → v = .float fmt x → motive) (other : Value → motive) :
    evalPure.match_13 (motive := fun _ => motive) (Value.ofOpt g o) bool float other = other (Value.ofOpt g o) := by
  cases o <;> rfl

attribute [air_sem] cmpPtr_ofOpt cmpPure_ofOpt

namespace Cert

variable {α : Type} {enc : α → Value}

/-- `plainEq` decides the equality of the values that `enc` encodes. -/
def PlainEq (enc : α → Value) : Prop := ∀ a b, ∃ r, plainEq (enc a) (enc b) = pure r ∧ (r = true ↔ a = b)

/-- `PlainEq` of the payloads of two optionals. -/
def PayloadEq (enc : α → Value) : Prop := PlainEq fun a => .optSome (enc a)

theorem plain_opt (h : PayloadEq enc) : PlainEq (Value.ofOpt enc)
  | none, none => ⟨true, by simp [Value.ofOpt, plainEq], by simp⟩
  | none, some _ | some _, none => ⟨false, by simp [Value.ofOpt, plainEq], by simp⟩
  | some a, some b =>
    let ⟨r, e, i⟩ := h a b
    ⟨r, e, by rw [i, Option.some.injEq]⟩

/-- An integer, and an enum by its tag. -/
theorem payload_int {s : Bool} {w : Nat} {bits : α → BitVec w} {of : BitVec w → α} (h : ∀ a, of (bits a) = a) :
    PayloadEq fun a => .int s w (bits a) := fun a b =>
  ⟨(bits a).toNat == (bits b).toNat, by simp [plainEq], by
    rw [beq_iff_eq, BitVec.toNat_inj]
    exact ⟨fun e => by rw [← h a, e, h b], fun e => e ▸ rfl⟩⟩

theorem payload_bool : PayloadEq Value.bool := fun a b => ⟨a == b, by simp [plainEq], beq_iff_eq⟩

theorem payload_void : PayloadEq fun _ : Unit => .void := fun _ _ => ⟨true, by simp [plainEq], by simp⟩

theorem payload_err : PayloadEq Value.errName := fun m n => ⟨m == n, by simp [plainEq], beq_iff_eq⟩

theorem payload_opt (h : PayloadEq enc) : PayloadEq (Value.ofOpt enc) := fun a b => by
  have e : plainEq (.optSome (Value.ofOpt enc a)) (.optSome (Value.ofOpt enc b)) =
      plainEq (Value.ofOpt enc a) (Value.ofOpt enc b) := by
    cases a <;> cases b <;> simp [plainEq, Value.ofOpt]
  show ∃ r, plainEq (.optSome _) (.optSome _) = _ ∧ _
  rw [e]
  exact plain_opt h a b

/-- The generated comparison of two values of the type. -/
theorem plainEq_via [BEq α] [LawfulBEq α] {dec : Value → α} {w w' : Value} (h : PlainEq enc) (hw : Encodes enc dec w)
    (hw' : Encodes enc dec w') : plainEq w w' = pure (dec w == dec w') := by
  obtain ⟨r, e, i⟩ := h (dec w) (dec w')
  rw [show enc (dec w) = w from hw, show enc (dec w') = w' from hw'] at e
  rw [e]
  refine congrArg pure ?_
  rw [Bool.eq_iff_iff, i, beq_iff_eq]

end Cert

end Air2Lean.Sem
