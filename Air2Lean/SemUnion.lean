import Air2Lean.SemStruct

/-!
# Tagged unions in certificates

The generated code holds a tagged union in an inductive type `U` with a constructor per field, the AIR
semantics (`Air2Lean/Sem.lean`, §Tagged unions) in the pair of its tag and the active field's payload.
A certificate (`Air2Lean/Certificate.lean`, `unionDecls`) relates the two by an encoding
`enc : U → Value` and a decoding `dec : Value → U`. This file proves once, for every number of fields and
every payload with a law, what it needs of them:

* `Typed.union`: the values of the union type are the encodings of their own decodings. The fields are a
  right-nested sum `τ` (`encCons`, `decCons`), as the fields of a struct are a right-nested product;
  `TypedAlts` goes by its shape.
* `unionField_pair`: a field's payload, read from the pair.

`U` also has a constructor `undef_f` per field, a payload that a retag left undefined (MM-13). It is no
value of the AIR type: its encoding is the tag alone. A certificate states its theorems for a union
argument `p` with `dec (enc p) = p`, which holds of every `p` without such a payload.
-/

namespace Air2Lean.Sem

/-- The tag value and the payload type of each field of the tagged union `t`; `none` for another type. -/
def unionAlts? (f : Func) (t : TyId) : Option (List (Value × TyId)) :=
  match tyOf f t with
  | .union _ _ (some _) fields => (List.range fields.size).mapM fun k =>
    (unionTagVal? f t k).bind fun g => (fields[k]?).map fun ft => (g, ft.2)
  | _ => none

/-- `v` is the pair of the tag of one of the fields `alts` and a payload of its type. -/
def altsOk (f : Func) (n : Nat) : List (Value × TyId) → Value → Bool
  | [], _ => false
  | (g, c) :: as, v =>
    if g = v.first then v.hasCount 2 && valOkIn f n c v.rest.first else altsOk f n as v

/-- `v` is the pair of the tag of one of the fields `alts` and a payload that passes the test `p` of its type. -/
def altsAny (p : TyId → Value → Bool) (alts : List (Value × TyId)) (v : Value) : Bool :=
  v.hasCount 2 && alts.any fun a => a.1 == v.first && p a.2 v.rest.first

theorem altsAny_of_ok {f : Func} {n : Nat} {p : TyId → Value → Bool} (h : ∀ c x, valOkIn f n c x = true → p c x = true)
    {v : Value} : ∀ {alts}, altsOk f n alts v = true → altsAny p alts v = true
  | [], ha => by cases ha
  | (g, c) :: alts, ha => by
    simp only [altsOk] at ha
    split at ha
    · next hg =>
      obtain ⟨hn, hx⟩ := Bool.and_eq_true_iff.1 ha
      simp [altsAny, hn, hg, h _ _ hx]
    · have := altsAny_of_ok h ha
      simp only [altsAny, Bool.and_eq_true, List.any_cons, Bool.or_eq_true] at this ⊢
      exact ⟨this.1, .inr this.2⟩

/-- The payload of a pair whose tag is `g`, of a union whose first field alone has it. -/
theorem altsAny_head {p : TyId → Value → Bool} {g : Value} {c : TyId} {alts : List (Value × TyId)} {v : Value}
    (hg : (alts.all fun a => decide (g ≠ a.1)) = true) (he : g = v.first) (h : altsAny p ((g, c) :: alts) v = true) :
    p c v.rest.first = true := by
  simp only [altsAny, List.any_cons, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨-, ⟨-, h⟩ | ⟨a, ha, hf, -⟩⟩ := h
  · exact h
  · exact absurd (he.trans hf.symm) (of_decide_eq_true (List.all_eq_true.1 hg a ha))

/-- The rest of the fields, for a pair with another tag than the first. -/
theorem altsAny_tail {p : TyId → Value → Bool} {g : Value} {c : TyId} {alts : List (Value × TyId)} {v : Value}
    (he : g ≠ v.first) (h : altsAny p ((g, c) :: alts) v = true) : altsAny p alts v = true := by
  simp only [altsAny, List.any_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, h.2.resolve_left fun h => he h.1⟩

/-! The encoding and the decoding of a sum of payloads, by the tag `g` of its first field. The last field
needs no test. -/

def encLast {α : Type} (g : Value) (enc : α → Value) (a : α) : Value := .ofList [g, enc a]

def encCons {α β : Type} (g : Value) (enc : α → Value) (encs : β → Value) : α ⊕ β → Value
  | .inl a => .ofList [g, enc a]
  | .inr b => encs b

def decLast {α : Type} (dec : Value → α) (v : Value) : α := dec v.rest.first

def decCons {α β : Type} (g : Value) (dec : Value → α) (decs : Value → β) (v : Value) : α ⊕ β :=
  if g = v.first then .inl (dec v.rest.first) else .inr (decs v)

/-- `Typed` for the fields `alts` of a union. -/
structure TypedAlts {τ : Type} (f : Func) (n : Nat) (alts : List (Value × TyId)) (enc : τ → Value)
    (dec : Value → τ) : Prop where
  ok_of : ∀ {v}, enc (dec v) = v → altsOk f n alts v = true
  inv : ∀ v, altsOk f n alts v = true → v = enc (dec v)

variable {f : Func} {n : Nat} {t : TyId}

theorem pair_of_hasCount {v : Value} (h : v.hasCount 2 = true) : v = .ofList [v.first, v.rest.first] := by
  simp only [Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at h
  obtain ⟨vs, hi, hn⟩ := h
  obtain rfl := ofList_of_items? hi
  match vs, hn with
  | [_, _], _ => rfl

/-- The pair of `g` and an encoded payload that `v` is. -/
theorem pair_ok {α : Type} {enc : α → Value} {dec : Value → α} (h : Typed f n t enc dec) {g v : Value}
    (hv : Value.ofList [g, enc (dec v.rest.first)] = v) :
    g = v.first ∧ (v.hasCount 2 && valOkIn f n t v.rest.first) = true := by
  have hg : g = v.first := congrArg Value.first hv
  have hx : enc (dec v.rest.first) = v.rest.first := congrArg (·.rest.first) hv
  refine ⟨hg, ?_⟩
  rw [h.ok_of hx, ← hv]; rfl

theorem TypedAlts.last {α : Type} {g : Value} {enc : α → Value} {dec : Value → α} (h : Typed f n t enc dec) :
    TypedAlts f n [(g, t)] (encLast g enc) (decLast dec) where
  ok_of hv := by
    obtain ⟨hg, hk⟩ := pair_ok h hv
    simp only [altsOk, ite_eq_left hg, hk]
  inv v hv := by
    simp only [altsOk] at hv
    split at hv
    · next hg =>
      obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.1 hv
      simp only [encLast, decLast]
      rw [← h.inv _ hk, hg]
      exact pair_of_hasCount hn
    · cases hv

theorem TypedAlts.cons {α β : Type} {g : Value} {enc : α → Value} {dec : Value → α}
    {alts : List (Value × TyId)} {encs : β → Value} {decs : Value → β} (h : Typed f n t enc dec)
    (hs : TypedAlts f n alts encs decs) :
    TypedAlts f n ((g, t) :: alts) (encCons g enc encs) (decCons g dec decs) where
  ok_of {v} hv := by
    simp only [altsOk, decCons] at hv ⊢
    split at hv
    · next hg => rw [ite_eq_left hg]; exact (pair_ok h hv).2
    · next hg => rw [ite_eq_right hg]; exact hs.ok_of hv
  inv v hv := by
    simp only [altsOk, decCons] at hv ⊢
    split at hv
    · next hg =>
      obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.1 hv
      simp only [ite_eq_left hg, encCons]
      rw [← h.inv _ hk, hg]
      exact pair_of_hasCount hn
    · next hg => simp only [ite_eq_right hg, encCons]; exact hs.inv v hv

/-- The tag of a field is a value of the tag enum. -/
theorem valOkIn_unionTag {name layout : String} {tag : TyId} {fields : Array (String × TyId)} {k : Nat}
    {g : Value} (h : f.types[t]? = some (.union name layout (some tag) fields))
    (hg : unionTagVal? f t k = some g) : valOkIn f (n + 1) tag g = true := by
  simp only [unionTagVal?, unionTagOf?, tyOf, h, Option.getD_some, Option.map_eq_some_iff] at hg
  obtain ⟨⟨s, w, v⟩, hg, rfl⟩ := hg
  split at hg
  case h_2 => cases hg
  next _ _ _ tagName tagTy tagFields s' w' _ _ ht he _ =>
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hg
  obtain ⟨⟨m, v'⟩, hf, rfl, rfl, rfl⟩ := hg
  have ht : f.types[tag]? = some (.enum tagName tagTy true tagFields) := by
    cases hq : f.types[tag]? with
    | none => simp [hq] at ht
    | some q => simp [hq] at ht; rw [ht]
  have he : f.types[tagTy]? = some (.int s' w') := by
    simp only [enumTag?, tyOf, ht, Option.getD_some, intTy?] at he
    cases hq : f.types[tagTy]? with
    | none => simp [hq] at he
    | some q => rw [hq] at he; cases q <;> simp_all
  simp only [valOkIn, ht, he, Option.any_some, valOk, BEq.rfl, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.true_and, Value.named, Array.any_eq_true']
  exact ⟨_, Array.mem_of_find?_eq_some hf, by simp⟩

/-- The values of a tagged union, field by field. -/
theorem valOkIn_union {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} (h : f.types[t]? = some (.union name layout (some tag) fields))
    (ha : unionAlts? f t = some alts) (v : Value) : valOkIn f (n + 2) t v = altsOk f (n + 1) alts v := by
  have hty : tyOf f t = .union name layout (some tag) fields := by simp [tyOf, h]
  simp only [unionAlts?, hty] at ha
  have hu : unionTy f t = true := by
    simp only [unionTy, hty, List.all_eq_true]
    have key : ∀ (ks : List Nat) (alts : List (Value × TyId)), (ks.mapM fun k =>
        (unionTagVal? f t k).bind fun g => (fields[k]?).map fun ft => (g, ft.2)) = some alts →
        ∀ k ∈ ks, (unionTagOf? f t k).isSome = true := by
      intro ks
      induction ks with
      | nil => intro _ _ _ hk; cases hk
      | cons k ks ih =>
        intro alts h i hi
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, unionTagVal?,
          Option.map_eq_some_iff] at h
        obtain ⟨_, ⟨_, ⟨_, hg, _⟩, _⟩, _, has, _⟩ := h
        cases hi with
        | head => rw [hg]; rfl
        | tail _ hi => exact ih _ has i hi
    exact key _ _ ha
  have key : ∀ (ks : List Nat) (alts : List (Value × TyId)), (ks.mapM fun k =>
      (unionTagVal? f t k).bind fun g => (fields[k]?).map fun ft => (g, ft.2)) = some alts →
      altsOk f (n + 1) alts v = (v.hasCount 2 && match ks.find? fun k => unionTagVal? f t k == some v.first with
        | some k => valOkIn f (n + 1) ((fields[k]?.map (·.2)).getD f.types.size) v.rest.first
        | none => false) := by
    intro ks
    induction ks with
    | nil => intro alts h; cases h; simp [altsOk]
    | cons k ks ih =>
      intro alts h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, ⟨g, hg, ft, hf, rfl⟩, as, has, hp⟩ := h
      cases hp
      by_cases he : g = v.first
      · simp [altsOk, hg, he, hf]
      · have hb : (unionTagVal? f t k == some v.first) = false := by simp [hg, he]
        simp only [altsOk, ite_eq_right he, List.find?_cons, hb, ih as has]
  rw [key _ _ ha]
  simp only [valOkIn, h, hu, Bool.true_and]
  cases hc : v.hasCount 2 with
  | false => rfl
  | true =>
    obtain ⟨g, x, rfl⟩ : ∃ g x, v = .ofList [g, x] := ⟨_, _, pair_of_hasCount hc⟩
    simp only [unionPayloadTy, hty, Value.items?_ofList, Option.getD_some, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    change (valOkIn f (n + 1) tag g && valOkIn f (n + 1) (match (List.range fields.size).find? fun k =>
      unionTagVal? f t k == some g with
      | some k => (fields[k]?.map (·.2)).getD f.types.size
      | none => f.types.size) x) = match (List.range fields.size).find? fun k => unionTagVal? f t k == some g with
      | some k => valOkIn f (n + 1) ((fields[k]?.map (·.2)).getD f.types.size) x
      | none => false
    cases hk : (List.range fields.size).find? fun k => unionTagVal? f t k == some g with
    | some k =>
      have hg := List.find?_some hk
      simp only [beq_iff_eq] at hg
      rw [valOkIn_unionTag h hg, Bool.true_and]
    | none =>
      cases x <;> simp [valOkIn, carriedTy?]

/-- A tagged union: the pair of its tag and its active field's payload. `enc` and `dec` are those of the
sum of the fields, on the values without an undefined payload (`ofSum`). -/
theorem Typed.union {σ τ : Type} {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {enc : σ → Value} {encs : τ → Value} {decs : Value → τ} {ofSum : τ → σ}
    (h : f.types[t]? = some (.union name layout (some tag) fields)) (ha : unionAlts? f t = some alts)
    (henc : ∀ x, enc (ofSum x) = encs x) (hs : TypedAlts f (n + 1) alts encs decs) :
    Typed f (n + 2) t enc fun v => ofSum (decs v) where
  ok_of hv := by rw [valOkIn_union h ha]; exact hs.ok_of (by rw [← henc]; exact hv)
  inv v hv := by rw [henc]; exact hs.inv v (by rw [← valOkIn_union h ha]; exact hv)

/-! ## Operations -/

variable {k : Nat} {g g' x : Value}

/-- A field of the pair of the tag `g'` and the payload `x`. -/
theorem unionField_pair (h : unionTagVal? f t k = some g) :
    unionField f t k (.aggCons g' (.aggCons x .aggNil)) = if g = g' then pure x else throw .illegal := by
  simp only [unionField, Value.field, pure_bind, h, beq_iff_eq]

/-! A constant is evaluated at the function without its body (`constAgg`). -/

theorem unionTagVal?_noBody : unionTagVal? f.noBody t k = unionTagVal? f t k := rfl
theorem unionTy_noBody : unionTy f.noBody t = unionTy f t := rfl

attribute [air_sem] unionField_pair unionTagVal?_noBody unionTy_noBody

end Air2Lean.Sem
