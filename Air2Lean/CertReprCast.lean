import Air2Lean.SemStored
import Air2Lean.SemTupleStored
import Air2Lean.SemErrStore
import ZigLean.EndianLemmas

/-!
# Casts of a value's bytes in certificates

Up to Zig 0.16 a `@bitCast` with an array, a vector or an `extern` struct on a side reinterprets the bytes in memory
(`Sem.reprCast`). The interpreter encodes and decodes through its dictionaries of the two types, the generated code
through the registered or named ones (`Zig.reprCast`). `reprCast_via` relates the two from `ReprStored` of both types,
whatever the two types, the byte order and the width of a pointer are.

`ReprStored` is `Stored` for the dictionaries of a cast (`reprEncOf`), with a rule per kind of type. They are those in
memory but for an optional, whose flag byte a cast makes of any bits, and an error, whose bytes are its code in the
compilation's numbering (`reprSame`, `ReprStored.same`). A tagged union with such a part has no rule.
-/

namespace Air2Lean.Sem

namespace Cert

variable {f : Func} {s t : TyId} {α β : Type} {enc₁ : α → Value} {dec : Value → α} {enc₂ : β → Value}
  {e₁ : Zig.Enc α} {e₂ : Zig.Enc β}

/-- Is the dictionary of `t` in a representation cast the one in memory? Not that of a pointer, an optional, an error or
a tagged union, at any depth. -/
def reprSame (f : Func) : Nat → TyId → Bool
  | 0, _ => true
  | n + 1, t =>
    match f.types[t]? with
    | some (.ptr ..) | some (.errorSet _) | some (.optional _) | some (.errorUnion ..)
    | some (.union _ _ (some _) _) => false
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
    · cases h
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

/-! ## The dictionaries of a cast -/

/-- The dictionary of the type `t` of `f` in a representation cast, at the nesting `n`, is `e` on encodings. -/
def ReprStored {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (e : Zig.Enc α) : Prop :=
  StoredBy (reprEncOf f n) f n t enc e

section
variable {f : Func} {n : Nat} {t c : TyId} {α : Type} {enc : α → Value} {e : Zig.Enc α}

/-- A type without an optional, an error or a tagged union in it has its dictionary in memory. -/
theorem ReprStored.same (h : Stored f n t enc e) (hs : reprSame f n t = true) : ReprStored f n t enc e := by
  obtain ⟨d, hd, hv⟩ := h
  exact ⟨d, (reprEncOf_same n t hs).trans hd, hv⟩

theorem _root_.Air2Lean.Sem.EncVia.optRepr {ok : Value → Prop} {d : Zig.Enc Value} (h : EncVia ok enc d e) :
    EncVia (fun | .optSome v => ok v | _ => True) (Value.ofOpt enc) (reprOptEnc d) (Zig.Enc.optionRepr e) := by
  have ho := h.opt
  refine ⟨ho.size, ho.align, fun a ha => ?_, fun bs => ?_⟩
  · refine Eq.trans ?_ (ho.encode a ha)
    cases a <;> rfl
  · have hd : (Value.ofOpt id <$> (Zig.Enc.optionWith d).decode bs : Zig.Result Value) =
        Value.ofOpt enc <$> (Zig.Enc.optionWith e).decode bs := by
      refine Eq.trans ?_ (ho.decode bs)
      exact congrArg (· <$> (Zig.Enc.optionWith d).decode bs) (funext fun a => by cases a <;> rfl)
    show Value.ofOpt id <$> (match (bs[d.size]? : Option Zig.Byte) with
        | some (.int 0) | some (.int 1) => (Zig.Enc.optionWith d).decode bs
        | _ => throw Zig.Error.unspecified : Zig.Result (Option Value)) =
      Value.ofOpt enc <$> (match (bs[e.size]? : Option Zig.Byte) with
        | some (.int 0) | some (.int 1) => (Zig.Enc.optionWith e).decode bs
        | _ => throw Zig.Error.unspecified : Zig.Result (Option α))
    rw [h.size]
    split
    · exact hd
    · exact hd
    · rfl

/-- An optional that is no pointer and no error. -/
theorem ReprStored.opt (h : f.types[t]? = some (.optional c))
    (hp : (f.types[c]? matches some (.ptr ..) | some (.errorSet _)) = false) (hc : ReprStored f n c enc e) :
    ReprStored f (n + 1) t (Value.ofOpt enc) (Zig.Enc.optionRepr e) := by
  obtain ⟨d, hd, hv⟩ := hc
  refine ⟨reprOptEnc d, ?_, hv.optRepr.size, hv.optRepr.align, fun a ha => hv.optRepr.encode a ?_, hv.optRepr.decode⟩
  · simp only [reprEncOf, h]
    split
    · next hT => simp [hT] at hp
    · next hT => simp [hT] at hp
    · rw [hd]; rfl
  · cases a with
    | none => trivial
    | some a => simp [valOkIn, h, Value.ofOpt] at ha; exact ha.2

theorem ReprStored.array {len : Nat} {s : Bool} {m : Nat} (h : f.types[t]? = some (.array len c s))
    (hn : (len + if s then 1 else 0) = m) (hc : ReprStored f n c enc e) :
    ReprStored f (n + 1) t (Value.ofArr enc : Vector α m → Value) (Zig.Enc.vectorWith m e) := by
  obtain ⟨d, hd, he⟩ := hc
  have ha := he.array (n := m)
  refine ⟨arrayEnc m d, by simp only [reprEncOf, h, hd, Option.map_some, hn], ha.size, ha.align, fun a hv => ?_, ha.decode⟩
  simp only [valOkIn, h, Bool.and_eq_true, List.all_eq_true] at hv
  exact ha.encode a hv.2

/-- The errors of the set `s` in a cast: their codes of `b` bits in the numbering `names`. -/
theorem reprErr?_codes {b : Nat} {s : TyId} {names : Array String} {d : Option Zig.ErrorDomain}
    (ht : f.errorTable = some names) (hb : (b == 8 * Zig.intSize b) = true) (h : errCodes? f s = some (b, d)) :
    reprErr? f s = some (b, names, d) := by
  simp only [reprErr?, ht, h, hb, ↓reduceIte]

variable {b : Nat} {names : Array String} {d : Option Zig.ErrorDomain} {o : Zig.ByteOrder}

theorem ReprStored.err {s : Option (Array String)} (h : f.types[t]? = some (.errorSet s))
    (hr : reprErr? f t = some (b, names, d)) (ho : byteOrder f = o) :
    ReprStored f (n + 1) t Value.errName (Zig.errorCodeEnc b names d o) :=
  ⟨_, by simp only [reprEncOf, h, hr, Option.map_some, ho]; rfl, .of_via fun _ => rfl⟩

theorem ReprStored.optErr {s : Option (Array String)} (h : f.types[t]? = some (.optional c))
    (hs : f.types[c]? = some (.errorSet s)) (hl : (layoutOf f t == layoutOf f c) = true)
    (hr : reprErr? f c = some (b, names, d)) (ho : byteOrder f = o) :
    ReprStored f (n + 1) t (Value.ofOpt Value.errName) (Zig.optionalErrorCodeEnc b names d o) :=
  ⟨_, by simp only [reprEncOf, h, hs, hl, ↓reduceIte, hr, Option.map_some, ho]; rfl, .of_via fun a => by cases a <;> rfl⟩

theorem _root_.Air2Lean.Sem.EncVia.errCodeUnion {ok : Value → Prop} {dv : Zig.Enc Value} (h : EncVia ok enc dv e) :
    EncVia (fun | .errOk w => ok w | _ => True) (Value.ofExcept enc) (reprErrUnionEnc o b names d dv)
      (Zig.errorUnionCodeEnc b names d e o) := by
  refine ⟨?_, ?_, fun a ha => ?_, fun bs => ?_⟩
  · show Zig.errUnionSizeW b dv.size dv.align = Zig.errUnionSizeW b e.size e.align
    rw [h.size, h.align]
  · show Nat.max dv.align _ = Nat.max e.align _
    rw [h.align]
  · cases a with
    | ok a =>
      show Zig.writeBytes (Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b dv.size dv.align) .undef)
          (Zig.errUnionOffsetsW b dv.size dv.align).1 (Zig.codeBytes b names d o none))
          (Zig.errUnionOffsetsW b dv.size dv.align).2 (dv.encode (enc a)) =
        Zig.writeBytes (Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b e.size e.align) .undef)
          (Zig.errUnionOffsetsW b e.size e.align).1 (Zig.codeBytes b names d o none))
          (Zig.errUnionOffsetsW b e.size e.align).2 (e.encode a)
      rw [h.size, h.align, h.encode a ha]
    | error x =>
      show Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b dv.size dv.align) .undef)
          (Zig.errUnionOffsetsW b dv.size dv.align).1 (Zig.codeBytes b names d o (some x)) =
        Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b e.size e.align) .undef)
          (Zig.errUnionOffsetsW b e.size e.align).1 (Zig.codeBytes b names d o (some x))
      rw [h.size, h.align]
  · show (fun | .ok v => .errOk v | .error n => .errErr n : Except Zig.ErrName Value → Value) <$>
        (Zig.errOfCodeBytes b names d (bs.extract (Zig.errUnionOffsetsW b dv.size dv.align).1
          ((Zig.errUnionOffsetsW b dv.size dv.align).1 + Zig.errCodeSize b)) o >>= fun r => match r with
          | none => .ok <$> dv.decode (bs.extract (Zig.errUnionOffsetsW b dv.size dv.align).2
              ((Zig.errUnionOffsetsW b dv.size dv.align).2 + dv.size))
          | some x => pure (.error x)) =
      Value.ofExcept enc <$>
        (Zig.errOfCodeBytes b names d (bs.extract (Zig.errUnionOffsetsW b e.size e.align).1
          ((Zig.errUnionOffsetsW b e.size e.align).1 + Zig.errCodeSize b)) o >>= fun r => match r with
          | none => .ok <$> e.decode (bs.extract (Zig.errUnionOffsetsW b e.size e.align).2
              ((Zig.errUnionOffsetsW b e.size e.align).2 + e.size))
          | some x => pure (.error x))
    rw [h.size, h.align, map_bind, map_bind]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none =>
      show _ <$> Except.ok <$> dv.decode _ = _ <$> Except.ok <$> e.decode _
      rw [h.decode, Functor.map_map, Functor.map_map, Functor.map_map]; rfl
    | some x => rfl

theorem ReprStored.errUnion {s : TyId} (h : f.types[t]? = some (.errorUnion s c))
    (hr : reprErr? f s = some (b, names, d)) (ho : byteOrder f = o)
    (hl : (layoutOf f t == some ((Zig.errorUnionCodeEnc b names d e o).size, (Zig.errorUnionCodeEnc b names d e o).align)) = true)
    (hc : ReprStored f n c enc e) :
    ReprStored f (n + 1) t (Value.ofExcept enc) (Zig.errorUnionCodeEnc b names d e o) := by
  subst ho
  obtain ⟨dv, hd, hv⟩ := hc
  have he := hv.errCodeUnion (o := byteOrder f) (b := b) (names := names) (d := d)
  refine ⟨reprErrUnionEnc (byteOrder f) b names d dv, ?_, he.size, he.align, fun a ha => he.encode a ?_, he.decode⟩
  · simp only [reprEncOf, h, hr, hd, he.size, he.align, hl, ↓reduceIte]
  · cases a with
    | ok a => simpa only [Value.ofExcept, valOkIn, h] using ha
    | error _ => trivial

/-- An `auto` struct: the record of its fields, each in its dictionary of a cast. -/
theorem ReprStored.struct {σ τ : Type} {name layout : String} {fields : Array (String × TyId)} {l : Layout}
    {size align : Nat} {items : τ → List Value} {ps : Zig.Enc.Parts τ} {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "auto") = true)
    (hly : f.layouts[t]? = some l) (hsz : l.size = some size) (hal : l.align = some align)
    (hof : (l.offsets.size == fields.size) = true) (hto : ∀ x, toFields (ofFields x) = x)
    (hs : FieldsBy (reprEncOf f n) f n (fields.toList.map (·.2)) l.offsets.toList items ps) :
    ReprStored f (n + 1) t (fun a => .ofList (items (toFields a)))
      (Zig.Enc.record size align toFields ofFields ps) := by
  have hp : (layout == "packed") = false := by rw [eq_of_beq hl]; decide
  obtain ⟨d, hd, hv⟩ := FieldsBy.struct h hp hly hsz hal hof hto hs
  exact ⟨d, by simp only [reprEncOf, h, hl, ↓reduceIte]; exact hd, hv⟩

/-! ### The size of an encoding -/

/-- `sizedTy` for the dictionaries of a cast. -/
def reprSized (f : Func) : Nat → TyId → Bool
  | 0, _ => true
  | n + 1, t =>
    reprSame f (n + 1) t && sizedTy f (n + 1) t || match f.types[t]? with
    | some (.errorSet _) => true
    | some (.optional c) => f.types[c]? matches some (.errorSet _) || reprSized f n c
    | some (.array _ c _) | some (.errorUnion _ c) => reprSized f n c
    | some (.struct _ layout fields) => layout == "auto" && fields.toList.all (fun ft => reprSized f n ft.2) &&
        fieldsFit f.layouts[t]? (fields.toList.mapM fun ft => reprEncOf f n ft.2)
    | some (.tuple fields) =>
      fields.toList.all (reprSized f n) && fieldsFit f.layouts[t]? (fields.toList.mapM fun ft => reprEncOf f n ft)
    | _ => false

theorem codeBytes_size (b : Nat) (names : Array String) (d : Option Zig.ErrorDomain) (o : Zig.ByteOrder)
    (x : Option Zig.ErrName) : (Zig.codeBytes b names d o x).size = Zig.errCodeSize b := by
  have hi (c : BitVec b) : ((Zig.intEncOf o b).encode c).size = Zig.errCodeSize b :=
    (Zig.intEncOf_lawful o b).size_encode c
  unfold Zig.codeBytes
  split
  · exact hi _
  · split
    · exact hi _
    · exact Array.size_replicate ..

theorem sized_errCodeUnion (h : Sized e) : Sized (Zig.errorUnionCodeEnc b names d e o) := by
  obtain ⟨h1, h2, _⟩ := Zig.errUnionW_bounds b e.size e.align
  have hc (x : Option Zig.ErrName) : (Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b e.size e.align) Zig.Byte.undef)
      (Zig.errUnionOffsetsW b e.size e.align).1 (Zig.codeBytes b names d o x)).size =
        Zig.errUnionSizeW b e.size e.align := by
    rw [Zig.writeBytes_size _ _ _ (by rw [Array.size_replicate, codeBytes_size]; exact h1), Array.size_replicate]
  intro w
  cases w with
  | error x => exact hc (some x)
  | ok a =>
    have hw : ∀ bs : Array Zig.Byte, bs.size = Zig.errUnionSizeW b e.size e.align →
        (Zig.writeBytes bs (Zig.errUnionOffsetsW b e.size e.align).2 (e.encode a)).size =
          Zig.errUnionSizeW b e.size e.align := fun bs hs => by
      rw [Zig.writeBytes_size _ _ _ (by rw [hs, h a]; exact h2), hs]
    exact hw _ (hc none)

theorem sized_optRepr (h : Sized e) : Sized (Zig.Enc.optionRepr e) := fun a => h.option a

/-- **The size of an encoding** in a cast. -/
theorem reprEncOf_sized (f : Func) : ∀ (n : Nat) (t : TyId), reprSized f n t = true →
    ∀ d, reprEncOf f n t = some d → Sized d
  | 0, _, _, _, hd => by cases hd
  | n + 1, t, hs, d, hd => by
    have ih := reprEncOf_sized f n
    have hfields : ∀ {κ : Type} (ts : List κ) (g : κ → TyId), (ts.all fun x => reprSized f n (g x)) = true →
        ∀ es, (ts.mapM fun x => reprEncOf f n (g x)) = some es → ∀ e ∈ es, Sized e := by
      intro κ ts g h es hes e he
      obtain ⟨x, hx, hg⟩ := Option.mapM_mem _ _ es hes e he
      exact ih _ (List.all_eq_true.1 h x hx) _ hg
    rw [reprSized, Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with ⟨h1, h2⟩ | hs
    · exact encOf_sized f _ t h2 ((reprEncOf_same _ t h1).symm.trans hd)
    · rw [reprEncOf] at hd
      split at hs
      · next hT =>
        simp only [hT] at hd
        obtain ⟨⟨b, names, dom⟩, _, rfl⟩ := Option.map_eq_some_iff.1 hd
        exact Sized.via (e := Zig.errorCodeEnc b names dom (byteOrder f)) (fun x => codeBytes_size ..) _ _
      · next c hT =>
        simp only [hT] at hd
        split at hd
        · cases hd
        · split at hd
          · obtain ⟨⟨b, names, dom⟩, _, rfl⟩ := Option.map_eq_some_iff.1 hd
            exact Sized.via (e := Zig.optionalErrorCodeEnc b names dom (byteOrder f)) (fun x => codeBytes_size ..) _ _
          · cases hd
        · next h1 h2 =>
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
          rw [Bool.or_eq_true] at hs
          rcases hs with hs | hs
          · split at hs
            · next hE => exact (h2 _ hE).elim
            · cases hs
          · exact (sized_optRepr (ih _ hs _ he)).via _ _
      · next c _ hT =>
        simp only [hT] at hd
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
        exact (ih _ hs _ he).array _
      · next c hT =>
        simp only [hT] at hd
        split at hd
        · next he =>
          split at hd
          · cases hd
            exact (sized_errCodeUnion (ih _ hs _ he)).via _ _
          · cases hd
        · cases hd
      · next hT =>
        simp only [Bool.and_eq_true] at hs
        simp only [hT, hs.1.1, ↓reduceIte] at hd
        exact sized_structEncOf hd (hfields _ (fun ft : String × TyId => ft.2) hs.1.2) hs.2
      · next hT =>
        rw [Bool.and_eq_true] at hs
        simp only [hT] at hd
        exact sized_structEncOf hd (hfields _ id hs.1) hs.2
      · cases hs

/-- The fields of a tuple, each in its dictionary of a cast (`TupleParts`). -/
theorem reprTuple_last {o size align : Nat} (hz : reprSized f n t = true) (h : ReprStored f n t enc e) :
    TupleBy (reprEncOf f n) f n [t] [o] (Value.tupLast enc) size align [(o, e.size)]
      (Zig.Enc.tupleLast size align o e) := .last (reprEncOf_sized f n t hz) h

theorem reprTuple_cons {β : Type} {ts : List TyId} {o size align : Nat} {offs : List Nat} {encs : β → Value}
    {ranges : List (Nat × Nat)} {es : Zig.Enc β} (hz : reprSized f n t = true) (h : ReprStored f n t enc e)
    (hs : TupleBy (reprEncOf f n) f n ts offs encs size align ranges es) :
    TupleBy (reprEncOf f n) f n (t :: ts) (o :: offs) (Value.tupCons enc encs) size align ((o, e.size) :: ranges)
      (Zig.Enc.tupleCons o e es) := .cons (reprEncOf_sized f n t hz) h hs

theorem ReprStored.tuple {fields : Array TyId} {l : Layout} {size align : Nat} {ranges : List (Nat × Nat)}
    (h : f.types[t]? = some (.tuple fields)) (hly : f.layouts[t]? = some l)
    (hsz : l.size = some size) (hal : l.align = some align) (hof : (l.offsets.size == fields.size) = true)
    (hs : TupleBy (reprEncOf f n) f n fields.toList l.offsets.toList enc size align ranges e)
    (hok : Zig.LayoutOk size ranges = true) : ReprStored f (n + 1) t enc e := by
  obtain ⟨d, hd, hv⟩ := TupleBy.tuple h hly hsz hal hof hs hok
  exact ⟨d, by simp only [reprEncOf, h]; exact hd, hv⟩

end

/-! ## The cast -/

/-- `hv`, `hk`: the operand has only errors of its declared sets. -/
theorem reprCast_via {ok : α → Bool} (hd : hasDicts f = true) (h₁ : ReprStored f.noBody (f.types.size + 1) s enc₁ e₁)
    (h₂ : ReprStored f.noBody (f.types.size + 1) t enc₂ e₂) (hv : TypedOn f (f.types.size + 1) s enc₁ dec ok)
    {w : Value} (hw : Encodes enc₁ dec w) (hk : ok (dec w) = true) :
    reprCast f s t w = enc₂ <$> @Zig.reprCast β α e₁ e₂ (dec w) := by
  obtain ⟨d₁, hd₁, v₁⟩ := h₁
  obtain ⟨d₂, hd₂, v₂⟩ := h₂
  have hw : enc₁ (dec w) = w := hw
  have hok : valOkIn f.noBody (f.types.size + 1) s w = true := (valOkIn_noBody ..).trans (hv.ok_of hw hk)
  have he := v₁.encode (dec w) (by rw [hw]; exact hok)
  rw [hw] at he
  simp only [reprCast, reprEnc?, hd, ↓reduceIte, hd₁, hd₂, hok, Zig.reprCast, v₂.decode, v₂.size, he]

end Cert

end Air2Lean.Sem
