import Air2Lean.SemErrStore

/-!
# Tuple values in certificates

The generated code holds a Zig tuple `struct { A, B, C }` in the right-nested `A × B × C` (`Emit.lean`'s `emitTy`: the
field itself for one field, `Unit` for none), the AIR semantics in the aggregate of its fields' values. A tuple has no
name, so a certificate writes its encoding out: `Value.tupCons eA (Value.tupCons eB (Value.tupLast eC))`, and its
decoding `Value.unCons dA (Value.unCons dB (Value.unLast dC))`. Its place in memory: `Air2Lean/SemTupleStored.lean`.

* `Typed.tuple`, `TypedOn.tuple`: the values of the type, from those of the fields (`Air2Lean/SemStruct.lean`).
* `unCons_tupCons`, `unLast_tupLast`: a decoding undoes its encoding when those of the fields do.
-/

namespace Air2Lean.Sem

/-! ## Encoding and decoding -/

/-- The value of a tuple without fields. -/
def Value.tupNil (_ : Unit) : Value := .aggNil

/-- The value of a tuple's last field `a`, alone. -/
def Value.tupLast {α : Type} (e : α → Value) (a : α) : Value := .aggCons (e a) .aggNil

/-- The value of a tuple whose first field `e` encodes and the others `es`. -/
def Value.tupCons {α β : Type} (e : α → Value) (es : β → Value) (p : α × β) : Value := .aggCons (e p.1) (es p.2)

/-- The last field of the fields that are left. -/
def Value.unLast {α : Type} (d : Value → α) (v : Value) : α := d v.first

/-- The first of the fields that are left, and the others. -/
def Value.unCons {α β : Type} (d : Value → α) (ds : Value → β) (v : Value) : α × β := (d v.first, ds v.rest)

theorem tupNil_eq (u : Unit) : Value.tupNil u = .aggNil := rfl
theorem tupLast_eq {α : Type} (e : α → Value) (a : α) : Value.tupLast e a = .aggCons (e a) .aggNil := rfl
theorem tupCons_eq {α β : Type} (e : α → Value) (es : β → Value) (p : α × β) :
    Value.tupCons e es p = .aggCons (e p.1) (es p.2) := rfl

variable {α β : Type} {e : α → Value} {es : β → Value} {d : Value → α} {ds : Value → β}

theorem unLast_tupLast (h : ∀ a, d (e a) = a) (a : α) : (Value.tupLast e a).unLast d = a := h a

theorem unCons_tupCons (h : ∀ a, d (e a) = a) (hs : ∀ b, ds (es b) = b) (p : α × β) :
    (Value.tupCons e es p).unCons d ds = p := Prod.ext (h p.1) (hs p.2)

theorem unLast_cons (d : Value → α) (a b : Value) : (Value.aggCons a b).unLast d = d a := rfl
theorem unCons_cons (d : Value → α) (ds : Value → β) (a b : Value) : (Value.aggCons a b).unCons d ds = (d a, ds b) := rfl

/-! ## Values of the type -/

variable {f : Func} {n : Nat} {t : TyId} {τ : Type} {enc : τ → Value} {dec : Value → τ}

/-- `TypedFields` for the encoding of the fields as one aggregate. -/
def TypedTuple (f : Func) (n : Nat) (ts : List TyId) (enc : τ → Value) (dec : Value → τ) : Prop :=
  ∃ items, (∀ a, enc a = .ofList (items a)) ∧ TypedFields f n ts items dec

theorem TypedTuple.nil : TypedTuple f n [] Value.tupNil fun _ => () := ⟨fun _ => [], fun _ => rfl, .nil⟩

theorem TypedTuple.last (h : Typed f n t e d) : TypedTuple f n [t] (Value.tupLast e) (Value.unLast d) :=
  ⟨fun a => [e a], fun _ => rfl, .last h⟩

theorem TypedTuple.cons {ts : List TyId} (h : Typed f n t e d) (hs : TypedTuple f n ts es ds) :
    TypedTuple f n (t :: ts) (Value.tupCons e es) (Value.unCons d ds) := by
  obtain ⟨items, he, hf⟩ := hs
  exact ⟨fun p => e p.1 :: items p.2, fun p => congrArg (Value.aggCons _) (he p.2), .cons h hf⟩

/-- The fields of a value of a tuple type. -/
theorem valOkIn_tuple {fields : Array TyId} (h : f.types[t]? = some (.tuple fields)) (vs : List Value) :
    valOkIn f (n + 1) t (.ofList vs) = fieldsOk f n fields.toList vs := by
  simp only [valOkIn, h, Value.hasCount, Value.items?_ofList, Option.map_some, Option.getD_some, fieldsOk,
    Array.length_toList]
  rfl

/-- A value of a tuple type is the encoding of its decoding when its fields are. -/
private theorem tuple_inv {fields : Array TyId} {items : τ → List Value} (h : f.types[t]? = some (.tuple fields))
    (he : ∀ a, enc a = .ofList (items a)) (hi : ∀ vs, fieldsOk f n fields.toList vs = true → vs = items (dec (.ofList vs)))
    (v : Value) (hv : valOkIn f (n + 1) t v = true) : v = enc (dec v) := by
  have hc : ∃ vs, v = .ofList vs := by
    simp only [valOkIn, h, Value.hasCount, Bool.and_eq_true] at hv
    cases hi : v.items? with
    | none => simp [hi] at hv
    | some vs => exact ⟨vs, ofList_of_items? hi⟩
  obtain ⟨vs, rfl⟩ := hc
  rw [valOkIn_tuple h] at hv
  rw [he]
  exact congrArg _ (hi vs hv)

/-- A tuple: the aggregate of its fields. -/
theorem Typed.tuple {fields : Array TyId} (h : f.types[t]? = some (.tuple fields))
    (hs : TypedTuple f n fields.toList enc dec) : Typed f (n + 1) t enc dec := by
  obtain ⟨items, he, hf⟩ := hs
  constructor
  · intro v hv
    rw [he] at hv
    generalize hw : items (dec v) = vs at hv
    subst hv
    rw [valOkIn_tuple h]
    exact hf.ok_of hw
  · exact tuple_inv h he hf.inv

/-! With an error of a declared set in it (`Air2Lean/SemErrStore.lean`). -/

variable {ok : α → Bool} {oks : β → Bool} {okt : τ → Bool}

/-- `TypedFieldsOn` for the encoding of the fields as one aggregate. -/
def TypedTupleOn (f : Func) (n : Nat) (ts : List TyId) (enc : τ → Value) (dec : Value → τ) (ok : τ → Bool) : Prop :=
  ∃ items, (∀ a, enc a = .ofList (items a)) ∧ TypedFieldsOn f n ts items dec ok

theorem TypedTupleOn.last (h : TypedOn f n t e d ok) :
    TypedTupleOn f n [t] (Value.tupLast e) (Value.unLast d) ok := ⟨fun a => [e a], fun _ => rfl, .last h⟩

theorem TypedTupleOn.cons {ts : List TyId} (h : TypedOn f n t e d ok) (hs : TypedTupleOn f n ts es ds oks) :
    TypedTupleOn f n (t :: ts) (Value.tupCons e es) (Value.unCons d ds) (fun p => ok p.1 && oks p.2) := by
  obtain ⟨items, he, hf⟩ := hs
  exact ⟨fun p => e p.1 :: items p.2, fun p => congrArg (Value.aggCons _) (he p.2), .cons h hf⟩

theorem TypedOn.tuple {fields : Array TyId} (h : f.types[t]? = some (.tuple fields))
    (hs : TypedTupleOn f n fields.toList enc dec okt) : TypedOn f (n + 1) t enc dec okt := by
  obtain ⟨items, he, hf⟩ := hs
  constructor
  · intro v hv hk
    rw [he] at hv
    generalize hw : items (dec v) = vs at hv
    subst hv
    rw [valOkIn_tuple h]
    exact hf.ok_of hw hk
  · exact tuple_inv h he hf.inv
  · intro v hv
    simp only [errsIn, h, Bool.and_eq_true, Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at hv
    obtain ⟨⟨vs, hi, hn⟩, ha⟩ := hv
    rw [hi, Option.getD_some] at ha
    obtain rfl := ofList_of_items? hi
    exact hf.test (Bool.and_eq_true_iff.2 ⟨by simpa using hn, ha⟩)

/-! ## The types whose dictionaries give every value their size -/

/-- Are the fields of a struct or tuple, with their dictionaries, inside its size? -/
def fieldsFit (l : Option Layout) (encs : Option (List (Zig.Enc Value))) : Bool :=
  match l.bind (·.size), l, encs with
  | some size, some l, some encs => (l.offsets.toList.zip encs).all fun p => p.1 + p.2.size ≤ size
  | _, _, _ => true

/-- Are the tag and the payloads of a tagged union, with their dictionaries, inside its size? -/
def altsFit (te : Option (Zig.Enc Value)) (offs l : Option (Nat × Nat)) (parts : Option (List (Value × Zig.Enc Value))) :
    Bool :=
  match te, offs, l, parts with
  | some te, some (to, po), some (size, _), some parts =>
    decide (to + te.size ≤ size) && parts.all fun p => po + p.2.size ≤ size
  | _, _, _, _ => true

/-- The types whose dictionary (`encOf`) gives every value as many bytes as the type has (`encOf_sized` in
`Air2Lean/SemTupleStored.lean`): every struct, tuple and union in it has its fields inside its size. Of a vector, a
packed value with undetermined bits, an untagged union and a future it is `false`: their sizes have no rule. -/
def sizedTy (f : Func) : Nat → TyId → Bool
  | 0, _ => true
  | n + 1, t =>
    match f.types[t]? with
    | some (.int ..) | some (.float _) | some .bool | some .void | some .thread | some .io | some .ioGroup
    | some (.ptr ..) | some (.enum ..) | some (.errorSet _) => true
    | some (.optional c) | some (.array _ c _) | some (.errorUnion _ c) => sizedTy f n c
    | some (.struct _ layout fields) =>
      if layout == "packed" then (packable? f t).all (·.det)
      else fields.toList.all (fun ft => sizedTy f n ft.2) &&
        fieldsFit f.layouts[t]? (fields.toList.mapM fun ft => encOf f n ft.2)
    | some (.tuple fields) =>
      fields.toList.all (sizedTy f n) && fieldsFit f.layouts[t]? (fields.toList.mapM fun ft => encOf f n ft)
    | some (.union _ _ (some tag) fields) =>
      sizedTy f n tag && fields.toList.all (fun ft => sizedTy f n ft.2) &&
        altsFit (encOf f n tag) (unionOffsets? f t) (layoutOf f t)
          ((unionParts f fields).mapM fun ((_, ft), k) =>
            (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e))
    | _ => false

/-! ## The certificates' simp set -/

attribute [air_sem] tupNil_eq tupLast_eq tupCons_eq unLast_cons unCons_cons Prod.eta

end Air2Lean.Sem
