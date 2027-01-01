import Air2Lean.SemArray
import Air2Lean.SemUnion

/-!
# Stores of errors of a declared set

The Lean type `Zig.ErrName` has every name, a declared error set has some. So an encoding of a type with such a set in
it need not be a value of the type, and `Sem.Typed` does not hold: the interpreter's store is stuck at an error outside
the set, where the generated code writes. The two are equal at the values with an error of the set:

* `TypedOn f n t enc dec ok`: an encoding whose decoding passes the test `ok` is a value of the type `t`, and a value of
  the type passes it. One rule per kind of type; `ok` asks for each error in the value whether its set has it, and
  nothing of any other part (`TypedOn.typed`).
* `errsIn`: what the interpreter says of the errors in a value. An argument has it (`errsIn_of_valOk`), and so has a
  load (`Air2Lean/SemErrLoad.lean`).
* `Stored.storeEncOn`: at such a value a store is the generated one. The test is a side condition that a certificate's
  step proves of the value that it stores, by computing it (`Air2Lean/CertErrStore.lean`).
-/

namespace Air2Lean.Sem

open Zig

/-- Has every error in the value `v` of the type `t` a name of its declared set? The part of `valOkIn` that the Lean
type of an encoding does not say, as is that a tagged union has a payload (`Air2Lean/SemUndo.lean`). -/
def errsIn (f : Func) : Nat → TyId → Value → Bool
  | 0, _, _ => true
  | n + 1, t, v =>
    match f.types[t]? with
    | some (.errorSet _) => match v with
      | .errName name => errIn f t name
      | _ => false
    | some (.errorUnion s p) => match v with
      | .errOk w => errsIn f n p w
      | .errErr name => errIn f s name
      | _ => false
    | some (.optional c) => match v with
      | .optSome w => errsIn f n c w
      | _ => true
    | some (.array len c s) =>
      v.hasCount (len + if s then 1 else 0) && (v.items?.getD []).all fun x => errsIn f n c x
    | some (.struct _ layout fields) =>
      layout == "packed" || (v.hasCount fields.size &&
        (fields.toList.zip (v.items?.getD [])).all fun (ft, x) => errsIn f n ft.2 x)
    | some (.tuple fields) =>
      v.hasCount fields.size && (fields.toList.zip (v.items?.getD [])).all fun (ft, x) => errsIn f n ft x
    | some (.union _ _ (some _) _) => (unionAlts? f t).all fun alts => altsAny (fun c x => errsIn f n c x) alts v
    | some (.future c) => match v with
      | .aggCons _ (.aggCons (.optSome w) _) => errsIn f n c w
      | _ => true
    | _ => true

/-- A value of the type has errors of its sets only. -/
theorem errsIn_of_valOk (f : Func) : ∀ n t v, valOkIn f n t v = true → errsIn f n t v = true
  | 0, _, _, _ => rfl
  | n + 1, t, v, h => by
    have ih := errsIn_of_valOk f n
    have all {ι : Type} (g : ι → TyId) (l : List (ι × Value)) (hl : (l.all fun (i, x) => valOkIn f n (g i) x) = true) :
        (l.all fun (i, x) => errsIn f n (g i) x) = true :=
      List.all_eq_true.2 fun a ha => ih _ _ (List.all_eq_true.1 hl a ha)
    unfold errsIn
    split <;> rename_i ht
    · cases v <;> simp_all [valOkIn, valOk]
    · cases v <;> simp_all [valOkIn, valOk]
    · cases v <;> simp_all [valOkIn, valOk]
    · simp only [valOkIn, ht, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, List.all_eq_true.2 fun a ha => ih _ _ (List.all_eq_true.1 h.2 a ha)⟩
    · simp only [valOkIn, ht] at h
      split at h
      · next hp => rw [hp]; rfl
      · obtain ⟨hn, hl⟩ := Bool.and_eq_true_iff.1 h
        rw [hn, all (fun a : String × TyId => a.2) _ hl, Bool.and_self, Bool.or_true]
    · simp only [valOkIn, ht] at h
      obtain ⟨hn, hl⟩ := Bool.and_eq_true_iff.1 h
      rw [hn, all (fun a : TyId => a) _ hl, Bool.and_self]
    · cases ha : unionAlts? f t with
      | none => rfl
      | some alts =>
        cases n with
        | zero =>
          simp only [valOkIn, ht, Bool.and_eq_true] at h
          obtain ⟨-, hc, hl⟩ := h
          rw [pair_of_hasCount hc] at hl
          simp [Value.items?_ofList, valOkIn] at hl
        | succ n => exact altsAny_of_ok ih (valOkIn_union ht ha v ▸ h)
    · simp only [valOkIn, ht, Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      split
      · exact ih _ _ h
      · rfl
    · rfl

/-- `enc` and `dec` relate the Lean type `α` to the type `t` of `f`, as in `Typed`, at the values that pass `ok`. -/
structure TypedOn {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (dec : Value → α) (ok : α → Bool) :
    Prop where
  ok_of : ∀ {v}, enc (dec v) = v → ok (dec v) = true → valOkIn f n t v = true
  inv : ∀ v, valOkIn f n t v = true → v = enc (dec v)
  test : ∀ {v}, errsIn f n t v = true → ok (dec v) = true

/-- An argument passes the test of its type. -/
theorem TypedOn.arg {α : Type} {f : Func} {n : Nat} {t : TyId} {enc : α → Value} {dec : Value → α} {ok : α → Bool}
    (h : TypedOn f n t enc dec ok) {v : Value} (hv : valOkIn f n t v = true) : ok (dec v) = true :=
  h.test (errsIn_of_valOk f n t v hv)

/-- `errsIn` of the fields of a struct, as `fieldsOk`. -/
def fieldsErrsIn (f : Func) (n : Nat) (ts : List TyId) (vs : List Value) : Bool :=
  vs.length == ts.length && (ts.zip vs).all fun (t, x) => errsIn f n t x

theorem fieldsErrsIn_cons {f : Func} {n : Nat} {t : TyId} {ts : List TyId} {v : Value} {vs : List Value} :
    fieldsErrsIn f n (t :: ts) (v :: vs) = (errsIn f n t v && fieldsErrsIn f n ts vs) := by
  simp only [fieldsErrsIn, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases errsIn f n t v <;> simp

/-- `TypedOn` of the fields of a struct, as `TypedFields`. -/
structure TypedFieldsOn {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (items : τ → List Value) (dec : Value → τ)
    (ok : τ → Bool) : Prop where
  ok_of : ∀ {vs}, items (dec (.ofList vs)) = vs → ok (dec (.ofList vs)) = true → fieldsOk f n ts vs = true
  inv : ∀ vs, fieldsOk f n ts vs = true → vs = items (dec (.ofList vs))
  test : ∀ {vs}, fieldsErrsIn f n ts vs = true → ok (dec (.ofList vs)) = true

/-- The test of an optional and of an error union, by that of the payload and of the error. -/
def okOpt {α : Type} (ok : α → Bool) : Option α → Bool
  | none => true
  | some a => ok a

def okExcept {α : Type} (okErr : Zig.ErrName → Bool) (ok : α → Bool) : Except Zig.ErrName α → Bool
  | .error e => okErr e
  | .ok a => ok a

variable {f : Func} {n m : Nat} {t c : TyId} {α β : Type} {enc : α → Value} {dec : Value → α} {ok : α → Bool}

/-- A type without a declared error set. -/
theorem TypedOn.typed (h : Typed f n t enc dec) : TypedOn f n t enc dec fun _ => true :=
  ⟨fun hv _ => h.ok_of hv, h.inv, fun _ => rfl⟩

theorem TypedOn.err {names : Array String} (h : f.types[t]? = some (.errorSet (some names))) :
    TypedOn f (n + 1) t Value.errName Value.toErr fun e => names.toList.contains e where
  ok_of {v} hv hk := by rw [← hv]; simpa [valOkIn, h, errIn] using hk
  inv v hv := by cases v <;> simp_all [valOkIn, valOk, Value.toErr]
  test {v} hv := by cases v <;> simp_all [errsIn, errIn, Value.toErr]

theorem TypedOn.opt (h : f.types[t]? = some (.optional c)) (hp : optTy f t = true) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofOpt enc) (Value.toOpt dec) (okOpt ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toOpt, Value.ofOpt, okOpt]
    exact hc.ok_of hv hk
  inv v hv := by
    cases v <;> simp_all [valOkIn, valOk, Value.toOpt, Value.ofOpt]
    exact hc.inv _ hv
  test {v} hv := by
    cases v <;> simp_all [errsIn, Value.toOpt, okOpt]
    exact hc.test hv

/-- `E!T` with a declared `E`. -/
theorem TypedOn.errUnion {e : TyId} {names : Array String} (h : f.types[t]? = some (.errorUnion e c))
    (he : f.types[e]? = some (.errorSet (some names))) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec) (okExcept (fun e => names.toList.contains e) ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toExcept, Value.ofExcept, okExcept, errIn]
    exact hc.ok_of hv hk
  inv v hv := by
    cases v <;> simp_all [valOkIn, valOk, Value.toExcept, Value.ofExcept]
    exact hc.inv _ hv
  test {v} hv := by
    cases v <;> simp_all [errsIn, Value.toExcept, okExcept, errIn]
    exact hc.test hv

/-- `anyerror!T`. -/
theorem TypedOn.errUnionAny {e : TyId} (h : f.types[t]? = some (.errorUnion e c))
    (he : f.types[e]? = some (.errorSet none)) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec) (okExcept (fun _ => true) ok) where
  ok_of {v} hv hk := by
    cases v <;> simp_all [valOkIn, Value.toExcept, Value.ofExcept, okExcept, errIn]
    exact hc.ok_of hv hk
  inv v hv := by
    cases v <;> simp_all [valOkIn, valOk, Value.toExcept, Value.ofExcept]
    exact hc.inv _ hv
  test {v} hv := by
    cases v <;> simp_all [errsIn, Value.toExcept, okExcept, errIn]
    exact hc.test hv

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
  inv v hv := by simp only [valOkIn, h, hn] at hv; exact items_inv hc.inv hv
  test {v} hv := by
    simp only [errsIn, h, hn, Bool.and_eq_true, Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at hv
    obtain ⟨⟨vs, hi, hl⟩, ha⟩ := hv
    simp only [hi, Option.getD_some] at ha
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨i, hj, rfl⟩ := List.getElem_of_mem hx
    have hj : i < vs.length := by simpa [hl] using hj
    have hx : (v.toArr n dec).toList[i] = dec vs[i] := by simp [Value.toArr, hi, List.getD, hj]
    rw [hx]
    exact hc.test (List.all_eq_true.1 ha _ (List.getElem_mem hj))

theorem TypedFieldsOn.last (h : TypedOn f n t enc dec ok) :
    TypedFieldsOn f n [t] (fun a => [enc a]) (fun v => dec v.first) ok where
  ok_of {vs} hv hk := by
    match vs with
    | [] => cases hv
    | v :: vs =>
      obtain ⟨hv, rfl⟩ := List.cons.inj hv
      have hk : valOkIn f n t v = true := h.ok_of hv hk
      rw [fieldsOk_cons, hk]; rfl
  inv vs hv := by
    match vs with
    | [] => simp [fieldsOk] at hv
    | [v] =>
      rw [fieldsOk_cons, Bool.and_eq_true] at hv
      exact congrArg (· :: []) (h.inv v hv.1)
    | _ :: _ :: _ => simp [fieldsOk] at hv
  test {vs} hv := by
    match vs with
    | [] => simp [fieldsErrsIn] at hv
    | v :: vs => rw [fieldsErrsIn_cons, Bool.and_eq_true] at hv; exact h.test hv.1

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
  inv vs hv := by
    match vs with
    | [] => simp [fieldsOk] at hv
    | v :: vs =>
      rw [fieldsOk_cons, Bool.and_eq_true] at hv
      exact congr (congrArg List.cons (h.inv v hv.1)) (hs.inv vs hv.2)
  test {vs} hv := by
    match vs with
    | [] => simp [fieldsErrsIn] at hv
    | v :: vs =>
      rw [fieldsErrsIn_cons, Bool.and_eq_true] at hv
      exact Bool.and_eq_true_iff.2 ⟨h.test hv.1, hs.test hv.2⟩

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
  inv := struct_inv h hl hto hs.inv
  test {v} hv := by
    simp only [errsIn, h, hl, Bool.false_or, Bool.and_eq_true, Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at hv
    obtain ⟨⟨vs, hi, hn⟩, ha⟩ := hv
    rw [hi, Option.getD_some] at ha
    obtain rfl := ofList_of_items? hi
    rw [hto]
    refine hs.test ?_
    simp only [fieldsErrsIn, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map]
    exact ⟨by simpa using hn, ha⟩

/-- `TypedOn` for the fields `alts` of a union, as `TypedAlts`. -/
structure TypedAltsOn {τ : Type} (f : Func) (n : Nat) (alts : List (Value × TyId)) (enc : τ → Value) (dec : Value → τ)
    (ok : τ → Bool) : Prop where
  ok_of : ∀ {v}, enc (dec v) = v → ok (dec v) = true → altsOk f n alts v = true
  inv : ∀ v, altsOk f n alts v = true → v = enc (dec v)
  test : ∀ {v}, altsAny (fun c x => errsIn f n c x) alts v = true → ok (dec v) = true

/-- The test of a sum of payloads, by that of the first one. -/
def okCons {α β : Type} (ok : α → Bool) (oks : β → Bool) : α ⊕ β → Bool
  | .inl a => ok a
  | .inr b => oks b

/-- The pair of `g` and an encoded payload that passes its test. -/
private theorem pairOn_ok (h : TypedOn f n t enc dec ok) {g v : Value} (hv : Value.ofList [g, enc (dec v.rest.first)] = v)
    (hk : ok (dec v.rest.first) = true) : g = v.first ∧ (v.hasCount 2 && valOkIn f n t v.rest.first) = true := by
  have hg : g = v.first := congrArg Value.first hv
  have hx : enc (dec v.rest.first) = v.rest.first := congrArg (·.rest.first) hv
  refine ⟨hg, ?_⟩
  rw [h.ok_of hx hk, ← hv]; rfl

theorem TypedAltsOn.last {g : Value} (h : TypedOn f n t enc dec ok) :
    TypedAltsOn f n [(g, t)] (encLast g enc) (decLast dec) ok where
  ok_of hv hk := by
    obtain ⟨hg, hk⟩ := pairOn_ok h hv hk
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
  test {v} hv := by
    simp only [altsAny, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at hv
    exact h.test hv.2.2

theorem TypedAltsOn.cons {g : Value} {alts : List (Value × TyId)} {encs : β → Value} {decs : Value → β} {oks : β → Bool}
    (h : TypedOn f n t enc dec ok) (hs : TypedAltsOn f n alts encs decs oks)
    (hg : (alts.all fun a => decide (g ≠ a.1)) = true) :
    TypedAltsOn f n ((g, t) :: alts) (encCons g enc encs) (decCons g dec decs) (okCons ok oks) where
  ok_of {v} hv hk := by
    simp only [altsOk, decCons] at hv hk ⊢
    split at hv
    · next he => rw [ite_eq_left he] at hk ⊢; exact (pairOn_ok h hv hk).2
    · next he => rw [ite_eq_right he] at hk ⊢; exact hs.ok_of hv hk
  inv v hv := by
    simp only [altsOk, decCons] at hv ⊢
    split at hv
    · next he =>
      obtain ⟨hn, hk⟩ := Bool.and_eq_true_iff.1 hv
      simp only [ite_eq_left he, encCons]
      rw [← h.inv _ hk, he]
      exact pair_of_hasCount hn
    · next he => simp only [ite_eq_right he, encCons]; exact hs.inv v hv
  test {v} hv := by
    simp only [decCons]
    by_cases he : g = v.first
    · rw [ite_eq_left he]; exact h.test (altsAny_head hg he hv)
    · rw [ite_eq_right he]; exact hs.test (altsAny_tail he hv)

/-- A tagged union (`Typed.union`): the errors in its payload. -/
theorem TypedOn.union {σ τ : Type} {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {enc : σ → Value} {encs : τ → Value} {decs : Value → τ} {ofSum : τ → σ}
    {ok : σ → Bool} {oks : τ → Bool}
    (h : f.types[t]? = some (.union name layout (some tag) fields)) (ha : unionAlts? f t = some alts)
    (henc : ∀ x, enc (ofSum x) = encs x) (hs : TypedAltsOn f (n + 1) alts encs decs oks)
    (hok : ∀ x, ok (ofSum x) = oks x) : TypedOn f (n + 2) t enc (fun v => ofSum (decs v)) ok where
  ok_of hv hk := by rw [valOkIn_union h ha]; exact hs.ok_of (by rw [← henc]; exact hv) (by rw [← hok]; exact hk)
  inv v hv := by rw [henc]; exact hs.inv v (by rw [← valOkIn_union h ha]; exact hv)
  test {v} hv := by
    simp only [errsIn, h, ha, Option.all_some] at hv
    rw [hok]
    exact hs.test hv

/-- **A store of a value with an error of its declared sets** is the generated one. -/
theorem Stored.storeEncOn {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e)
    (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t) (ht : TypedOn f (f.types.size + 1) t enc dec ok)
    (p : Zig.Ptr) (al : Nat) {w : Value} (hw : enc (dec w) = w) (hk : ok (dec w) = true) :
    Sem.storeEnc f (some t) p al w = @Zig.store α e al p (dec w) :=
  h.storeEnc_ok hf p al hw (ht.ok_of hw hk)

/-- An error of the set `l` is one of a larger set. -/
theorem contains_sub {l m : List Zig.ErrName} {e : Zig.ErrName} (h : l.contains e = true)
    (hs : l.all m.contains = true) : m.contains e = true :=
  List.all_eq_true.1 hs e (List.contains_iff_mem.1 h)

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
