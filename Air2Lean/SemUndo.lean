import Air2Lean.SemTuple

/-!
# Decoding undoes encoding, at the values of a type

The generated type of a tagged union has values with an undefined payload, which no AIR value is
(`Air2Lean/SemUnion.lean`): `dec (enc a) = a` does not hold of those, nor of any value that holds one. It holds of every
other value, whatever the union is part of. `Undo f n t enc dec` states that by what the interpreter says of the encoding
(`errsIn`: each union in it is the pair of a tag and a payload), with one rule per kind of type. What a load gives has
it (`Stored.readUndo`, `Air2Lean/SemErrLoad.lean`).
-/

namespace Air2Lean.Sem

open Zig

/-- `dec` undoes `enc` at each `a` whose encoding has a payload in each tagged union. -/
def Undo {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (dec : Value → α) : Prop :=
  ∀ a, errsIn f n t (enc a) = true → dec (enc a) = a

variable {f : Func} {n m : Nat} {t c : TyId} {α β : Type} {enc : α → Value} {dec : Value → α}

/-- A type without a tagged union. -/
theorem Undo.of (h : ∀ a, dec (enc a) = a) : Undo f n t enc dec := fun a _ => h a

theorem Undo.opt (h : f.types[t]? = some (.optional c)) (hc : Undo f n c enc dec) :
    Undo f (n + 1) t (Value.ofOpt enc) (Value.toOpt dec)
  | none, _ => rfl
  | some a, ha => by
    simp only [errsIn, h, Value.ofOpt] at ha
    exact congrArg some (hc a ha)

theorem Undo.errUnion {e : TyId} (h : f.types[t]? = some (.errorUnion e c)) (hc : Undo f n c enc dec) :
    Undo f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec)
  | .error _, _ => rfl
  | .ok a, ha => by
    simp only [errsIn, h, Value.ofExcept] at ha
    exact congrArg Except.ok (hc a ha)

/-- Each item of the list is the decoding of its encoding. -/
def ItemsUndo (enc : α → Value) (dec : Value → α) : List α → Prop
  | [] => True
  | x :: xs => dec (enc x) = x ∧ ItemsUndo enc dec xs

theorem itemsUndo_iff : ∀ {xs : List α}, ItemsUndo enc dec xs ↔ ∀ x ∈ xs, dec (enc x) = x
  | [] => by simp [ItemsUndo]
  | x :: xs => by simp [ItemsUndo, itemsUndo_iff (xs := xs)]

/-- An array whose items are the decodings of their encodings. -/
theorem toArr_ofArr_of {v : Vector α n} (h : ItemsUndo enc dec v.toList) : (Value.ofArr enc v).toArr n dec = v := by
  have h := itemsUndo_iff.1 h
  simp only [Value.toArr, items?_ofArr, Option.getD_some]
  ext i hi
  have := h v[i] (by simp)
  simp [List.getD, this]

/-- `toArr_ofArr_of` for an array that a step makes. -/
theorem toArr_ofArr_mk {xs : List α} (hn : xs.toArray.size = n) (h : ItemsUndo enc dec xs) :
    (Value.ofArr enc (Vector.mk xs.toArray hn)).toArr n dec = Vector.mk xs.toArray hn := toArr_ofArr_of h

/-- The items of a defined array. -/
theorem items_undo {v : Vector α n} (h : (Value.ofArr enc v).toArr n dec = v) : ItemsUndo enc dec v.toList := by
  refine itemsUndo_iff.2 fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi : i < n := by simpa using hi
  have hx : v[i] = dec (enc v[i]) := by
    conv => lhs; rw [← h]
    simp [Value.toArr, items?_ofArr, List.getD]
  simpa using hx.symm

theorem Undo.array {len : Nat} {s : Bool} (h : f.types[t]? = some (.array len c s)) (hc : Undo f m c enc dec) :
    Undo f (m + 1) t (Value.ofArr enc : Vector α n → Value) (Value.toArr n dec) := fun v hv => by
  simp only [errsIn, h, items?_ofArr, Option.getD_some, Bool.and_eq_true, List.all_eq_true] at hv
  exact toArr_ofArr_of (itemsUndo_iff.2 fun x hx => hc x (hv.2 _ (List.mem_map_of_mem hx)))

/-- `Undo` for the fields of a struct or tuple, as `TypedFields`. -/
def UndoFields {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (items : τ → List Value) (dec : Value → τ) : Prop :=
  ∀ a, fieldsErrsIn f n ts (items a) = true → dec (.ofList (items a)) = a

theorem UndoFields.last (h : Undo f n t enc dec) : UndoFields f n [t] (fun a => [enc a]) (fun v => dec v.first) :=
  fun a ha => by
    rw [fieldsErrsIn_cons, Bool.and_eq_true] at ha
    exact h a ha.1

theorem UndoFields.cons {ts : List TyId} {items : β → List Value} {decs : Value → β} (h : Undo f n t enc dec)
    (hs : UndoFields f n ts items decs) :
    UndoFields f n (t :: ts) (fun p : α × β => enc p.1 :: items p.2) (fun v => (dec v.first, decs v.rest)) :=
  fun p hp => by
    rw [fieldsErrsIn_cons, Bool.and_eq_true] at hp
    exact Prod.ext (h p.1 hp.1) (hs p.2 hp.2)

/-- A struct (not `packed`, which holds no tagged union). -/
theorem Undo.struct {σ τ : Type} {name layout : String} {fields : Array (String × TyId)}
    {items : τ → List Value} {decs : Value → τ} {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hof : ∀ x, ofFields (toFields x) = x) (hs : UndoFields f n (fields.toList.map (·.2)) items decs) :
    Undo f (n + 1) t (fun a => .ofList (items (toFields a))) (fun v => ofFields (decs v)) := fun a ha => by
  simp only [errsIn, h, hl, Bool.false_or, Bool.and_eq_true, Value.hasCount, Value.items?_ofList, Option.map_some,
    Option.getD_some, beq_iff_eq, Option.some.injEq] at ha
  have hk : fieldsErrsIn f n (fields.toList.map (·.2)) (items (toFields a)) = true := by
    simp only [fieldsErrsIn, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map]
    exact ⟨by simpa using ha.1, ha.2⟩
  exact (congrArg ofFields (hs _ hk)).trans (hof a)

/-- `UndoFields` for the encoding of the fields as one aggregate. -/
def UndoTuple {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (enc : τ → Value) (dec : Value → τ) : Prop :=
  ∃ items, (∀ a, enc a = .ofList (items a)) ∧ UndoFields f n ts items dec

theorem UndoTuple.last (h : Undo f n t enc dec) : UndoTuple f n [t] (Value.tupLast enc) (Value.unLast dec) :=
  ⟨fun a => [enc a], fun _ => rfl, .last h⟩

theorem UndoTuple.cons {ts : List TyId} {encs : β → Value} {decs : Value → β} (h : Undo f n t enc dec)
    (hs : UndoTuple f n ts encs decs) : UndoTuple f n (t :: ts) (Value.tupCons enc encs) (Value.unCons dec decs) := by
  obtain ⟨items, he, hf⟩ := hs
  exact ⟨fun p => enc p.1 :: items p.2, fun p => congrArg (Value.aggCons _) (he p.2), .cons h hf⟩

theorem Undo.tuple {τ : Type} {fields : Array TyId} {enc : τ → Value} {dec : Value → τ}
    (h : f.types[t]? = some (.tuple fields)) (hs : UndoTuple f n fields.toList enc dec) : Undo f (n + 1) t enc dec := by
  obtain ⟨items, he, hf⟩ := hs
  intro a ha
  rw [he] at ha ⊢
  simp only [errsIn, h, Bool.and_eq_true, Value.hasCount, Value.items?_ofList, Option.map_some, Option.getD_some,
    beq_iff_eq, Option.some.injEq] at ha
  exact hf a (Bool.and_eq_true_iff.2 ⟨by simpa using ha.1, ha.2⟩)

/-- `Undo` for the fields `alts` of a union, as `TypedAlts`. -/
structure UndoAlts {τ : Type} (f : Func) (n : Nat) (alts : List (Value × TyId)) (enc : τ → Value) (dec : Value → τ) :
    Prop where
  tag : ∀ x, ∃ a ∈ alts, (enc x).first = a.1
  undo : ∀ x, altsAny (fun c x => errsIn f n c x) alts (enc x) = true → dec (enc x) = x

theorem UndoAlts.last {g : Value} (h : Undo f n t enc dec) : UndoAlts f n [(g, t)] (encLast g enc) (decLast dec) where
  tag _ := ⟨_, List.mem_singleton_self _, rfl⟩
  undo a ha := h a (altsAny_head (p := fun c x => errsIn f n c x) rfl rfl ha)

theorem UndoAlts.cons {g : Value} {alts : List (Value × TyId)} {encs : β → Value} {decs : Value → β}
    (h : Undo f n t enc dec) (hs : UndoAlts f n alts encs decs) (hg : (alts.all fun a => decide (g ≠ a.1)) = true) :
    UndoAlts f n ((g, t) :: alts) (encCons g enc encs) (decCons g dec decs) where
  tag
    | .inl _ => ⟨_, List.mem_cons_self .., rfl⟩
    | .inr b => by
      obtain ⟨a, ha, hb⟩ := hs.tag b
      exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩
  undo
    | .inl a, ha => by
      have hx := h a (altsAny_head (p := fun c x => errsIn f n c x) hg rfl ha)
      show (if g = g then Sum.inl (dec (enc a)) else _) = _
      rw [ite_eq_left rfl, hx]
    | .inr b, hb => by
      obtain ⟨a, ha, he⟩ := hs.tag b
      have hne : g ≠ (encs b).first := by rw [he]; exact of_decide_eq_true (List.all_eq_true.1 hg a ha)
      show (if g = (encs b).first then Sum.inl _ else Sum.inr (decs (encs b))) = _
      rw [ite_eq_right hne, hs.undo b (altsAny_tail hne hb)]

/-- A tagged union: a value without a payload has no encoding of the two parts that the interpreter asks for. -/
theorem Undo.union {σ τ : Type} {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {enc : σ → Value} {encs : τ → Value} {decs : Value → τ} {ofSum : τ → σ}
    (h : f.types[t]? = some (.union name layout (some tag) fields)) (ha : unionAlts? f t = some alts)
    (henc : ∀ x, enc (ofSum x) = encs x) (hsum : ∀ v, (enc v).hasCount 2 = true → ∃ x, ofSum x = v)
    (hs : UndoAlts f n alts encs decs) : Undo f (n + 1) t enc (fun v => ofSum (decs v)) := fun v hv => by
  simp only [errsIn, h, ha, Option.all_some] at hv
  obtain ⟨x, rfl⟩ := hsum v (Bool.and_eq_true_iff.1 hv).1
  rw [henc] at hv ⊢
  exact congrArg ofSum (hs.undo x hv)

/-! An array that a step makes, item by item. -/

-- `(rfl)` keeps the two out of `dsimp`, whose steps would leave no proof for the premise of `toArr_ofArr_of`.
theorem itemsUndo_nil : ItemsUndo enc dec [] = True := (rfl)
theorem itemsUndo_cons (x : α) (xs : List α) :
    ItemsUndo enc dec (x :: xs) = (dec (enc x) = x ∧ ItemsUndo enc dec xs) := (rfl)

/-- An item of a defined array. -/
theorem vindex_undo {v : Vector α n} (h : (Value.ofArr enc v).toArr n dec = v) {i : BitVec 64} {r : α}
    (hr : (Zig.vindex v i).run = some (.ok r)) : dec (enc r) = r := by
  unfold Zig.vindex at hr
  split at hr
  · cases hr; exact itemsUndo_iff.1 (items_undo h) _ (by simp)
  · cases hr

attribute [air_sem] toArr_ofArr_of toArr_ofArr_mk itemsUndo_nil itemsUndo_cons

end Air2Lean.Sem
