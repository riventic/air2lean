import Air2Lean.SemArray

/-!
# Stores of errors of a declared set

The Lean type `Zig.ErrName` has every name, a declared error set has some. So an encoding of a type with such a set in
it need not be a value of the type, and `Sem.Typed` does not hold: the interpreter's store is stuck at an error outside
the set, where the generated code writes. The two are equal at the values with an error of the set:

* `TypedOn f n t enc dec ok`: an encoding whose decoding passes the test `ok` is a value of the type `t`. One rule per
  kind of type; `ok` asks for each error in the value whether its set has it, and nothing of any other part
  (`TypedOn.typed`).
* `Stored.storeEncOn`: at such a value a store is the generated one. The test is a side condition that a certificate's
  step proves of the value that it stores, by computing it (`Air2Lean/CertErrStore.lean`).
-/

namespace Air2Lean.Sem

open Zig

/-- `enc` and `dec` relate the Lean type `α` to the type `t` of `f`, as in `Typed`, at the values that pass `ok`. -/
structure TypedOn {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (dec : Value → α) (ok : α → Bool) :
    Prop where
  ok_of : ∀ {v}, enc (dec v) = v → ok (dec v) = true → valOkIn f n t v = true

/-- `TypedOn` of the fields of a struct, as `TypedFields`. -/
structure TypedFieldsOn {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (items : τ → List Value) (dec : Value → τ)
    (ok : τ → Bool) : Prop where
  ok_of : ∀ {vs}, items (dec (.ofList vs)) = vs → ok (dec (.ofList vs)) = true → fieldsOk f n ts vs = true

/-- The test of an optional and of an error union, by that of the payload and of the error. -/
def okOpt {α : Type} (ok : α → Bool) : Option α → Bool
  | none => true
  | some a => ok a

def okExcept {α : Type} (okErr : Zig.ErrName → Bool) (ok : α → Bool) : Except Zig.ErrName α → Bool
  | .error e => okErr e
  | .ok a => ok a

variable {f : Func} {n m : Nat} {t c : TyId} {α β : Type} {enc : α → Value} {dec : Value → α} {ok : α → Bool}

/-- A type without a declared error set. -/
theorem TypedOn.typed (h : Typed f n t enc dec) : TypedOn f n t enc dec fun _ => true := ⟨fun hv _ => h.ok_of hv⟩

theorem TypedOn.err {names : Array String} (h : f.types[t]? = some (.errorSet (some names))) :
    TypedOn f (n + 1) t Value.errName Value.toErr fun e => names.toList.contains e where
  ok_of {v} hv hk := by rw [← hv]; simpa [valOkIn, h, errIn] using hk

theorem TypedOn.opt (h : f.types[t]? = some (.optional c)) (hp : optTy f t = true) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofOpt enc) (Value.toOpt dec) (okOpt ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toOpt, Value.ofOpt, okOpt]
    exact hc.ok_of hv hk

/-- `E!T` with a declared `E`. -/
theorem TypedOn.errUnion {e : TyId} {names : Array String} (h : f.types[t]? = some (.errorUnion e c))
    (he : f.types[e]? = some (.errorSet (some names))) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec) (okExcept (fun e => names.toList.contains e) ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toExcept, Value.ofExcept, okExcept, errIn]
    exact hc.ok_of hv hk

/-- `anyerror!T`. -/
theorem TypedOn.errUnionAny {e : TyId} (h : f.types[t]? = some (.errorUnion e c))
    (he : f.types[e]? = some (.errorSet none)) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec) (okExcept (fun _ => true) ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toExcept, Value.ofExcept, okExcept, errIn]
    exact hc.ok_of hv hk

theorem TypedOn.array {len : Nat} {s : Bool} (h : f.types[t]? = some (.array len c s))
    (hn : (len + if s then 1 else 0) = n) (hc : TypedOn f m c enc dec ok) :
    TypedOn f (m + 1) t (Value.ofArr enc : Vector α n → Value) (Value.toArr n dec) (arrAll ok) where
  ok_of {v} hv hk := by
    have hi : v.items? = some ((v.toArr n dec).toList.map enc) := by
      conv => lhs; rw [← hv]
      exact items?_ofArr _ _
    have hd : ∀ x ∈ (v.toArr n dec).toList, enc (dec (enc x)) = enc x ∧ dec (enc x) = x := by
      intro x hx
      obtain ⟨i, hn, rfl⟩ := List.getElem_of_mem hx
      have hj : i < n := by simpa using hn
      have hx : (v.toArr n dec)[i] = dec (enc (v.toArr n dec)[i]) := by
        conv => lhs; simp only [Value.toArr, Vector.getElem_ofFn]
        rw [hi]
        simp [List.getD, hj]
      simp only [Vector.getElem_toList]
      exact ⟨congrArg enc hx.symm, hx.symm⟩
    simp only [valOkIn, h, hn, Value.hasCount, hi, Option.map_some, List.length_map, Vector.length_toList, BEq.rfl,
      Bool.true_and, Option.getD_some, List.all_eq_true, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    refine hc.ok_of (hd x hx).1 ?_
    rw [(hd x hx).2]
    exact List.all_eq_true.1 hk x hx

theorem TypedFieldsOn.last (h : TypedOn f n t enc dec ok) :
    TypedFieldsOn f n [t] (fun a => [enc a]) (fun v => dec v.first) ok where
  ok_of {vs} hv hk := by
    match vs with
    | [] => cases hv
    | v :: vs =>
      obtain ⟨hv, rfl⟩ := List.cons.inj hv
      have hk : valOkIn f n t v = true := h.ok_of hv hk
      rw [fieldsOk_cons, hk]; rfl

theorem TypedFieldsOn.cons {ts : List TyId} {items : β → List Value} {decs : Value → β} {oks : β → Bool}
    (h : TypedOn f n t enc dec ok) (hs : TypedFieldsOn f n ts items decs oks) :
    TypedFieldsOn f n (t :: ts) (fun p : α × β => enc p.1 :: items p.2) (fun v => (dec v.first, decs v.rest))
      (fun p => ok p.1 && oks p.2) where
  ok_of {vs} hv hk := by
    match vs with
    | [] => cases hv
    | v :: vs =>
      obtain ⟨hv, hvs⟩ := List.cons.inj hv
      obtain ⟨hk, hks⟩ := Bool.and_eq_true_iff.1 hk
      have hk : valOkIn f n t v = true := h.ok_of hv hk
      have hks : fieldsOk f n ts vs = true := hs.ok_of hvs hks
      rw [fieldsOk_cons, hk, hks]; rfl

/-- A struct (not `packed`): each of its fields. -/
theorem TypedOn.struct {σ τ : Type} {name layout : String} {fields : Array (String × TyId)}
    {items : τ → List Value} {decs : Value → τ} {toFields : σ → τ} {ofFields : τ → σ} {oks : τ → Bool}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hto : ∀ x, toFields (ofFields x) = x) (hs : TypedFieldsOn f n (fields.toList.map (·.2)) items decs oks) :
    TypedOn f (n + 1) t (fun a => .ofList (items (toFields a))) (fun v => ofFields (decs v))
      (fun a => oks (toFields a)) where
  ok_of {v} hv hk := by
    obtain ⟨vs, rfl⟩ : ∃ vs, v = .ofList vs := ⟨_, hv.symm⟩
    rw [hto] at hv hk
    have hk := hs.ok_of (vs := vs) (Option.some.inj ((Value.items?_ofList _).symm.trans
      ((congrArg Value.items? hv).trans (Value.items?_ofList _)))) hk
    simp only [fieldsOk, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map] at hk
    simp only [valOkIn, h, hl, Value.hasCount, Value.items?_ofList]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, hk.1, Option.getD_some, Bool.and_eq_true]
    exact ⟨by simp, hk.2⟩

/-- **A store of a value with an error of its declared sets** is the generated one. -/
theorem Stored.storeEncOn {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e)
    (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t) (ht : TypedOn f (f.types.size + 1) t enc dec ok)
    (p : Zig.Ptr) (al : Nat) {w : Value} (hw : enc (dec w) = w) (hk : ok (dec w) = true) :
    Sem.storeEnc f (some t) p al w = @Zig.store α e al p (dec w) :=
  h.storeEnc_ok hf p al hw (ht.ok_of hw hk)

/-! The test computes at the value of a step: a constant, a parameter with its hypothesis, a payload, and aggregates
of these. -/

theorem okOpt_none (ok : α → Bool) : okOpt ok none = true := rfl
theorem okOpt_some (ok : α → Bool) (a : α) : okOpt ok (some a) = ok a := rfl
theorem okExcept_error (okErr : Zig.ErrName → Bool) (ok : α → Bool) (e : Zig.ErrName) :
    okExcept okErr ok (.error e) = okErr e := rfl
theorem okExcept_ok (okErr : Zig.ErrName → Bool) (ok : α → Bool) (a : α) : okExcept okErr ok (.ok a) = ok a := rfl
theorem arrAll_mk (ok : α → Bool) (l : List α) (h : l.toArray.size = n) :
    arrAll ok (⟨l.toArray, h⟩ : Vector α n) = l.all ok := rfl

-- `↓`: a payload is decoded before `simp` unfolds the decoding of its parts under the binder, where the fact of an array
-- (`<air>_dec<t>`) no longer applies.
attribute [air_sem ↓] toOpt_some toExcept_ok
attribute [air_sem] okOpt_none okOpt_some okExcept_error okExcept_ok arrAll_mk

end Air2Lean.Sem
