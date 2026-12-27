import Air2Lean.CertPlace

/-!
# Packed structs in certificates

The interpreter holds a packed struct as the aggregate of its fields and reads its bits through the dictionary
`structPacked` of the fields' dictionaries; the generated code has a structure with a registered `Zig.Packed`
instance. `PackedLaw.struct` relates the two from the relations of the fields, at any nesting: `PackedFields` is the
same for a list of fields from the bit `o` on, with a rule for the last field and one for a field before others.

A packed struct as a value (`Typed.packed`), in memory (`Stored.packed`), behind a pointer to bits
(`Cert.loadPlace_via`) and in an atomic op (`Cert.atomicLoadBits_via`) follow from this one relation.
-/

namespace Air2Lean.Sem

open Zig (Result Packed)

namespace Cert

/-! ## The values of a dictionary -/

/-- `PackedVia`, and `dec` inverts `enc` on the values of the dictionary `d`, which hold no register's address. -/
structure PackedLaw {E : Type} (d : PackedDict) (i : Packed E d.bits) (enc : E → Value) (dec : Value → E) : Prop where
  via : PackedVia d i enc
  inv : ∀ v, d.ok v = true → v = enc (dec v)
  cell : ∀ a, (enc a).noCell = true

theorem PackedLaw.int (s : Bool) (w : Nat) :
    PackedLaw (intPacked s w) (inferInstance : Packed (BitVec w) w) (Value.int s w) (Value.toBV w) where
  via := .int s w
  inv v h := valOk_int (by cases v <;> simp_all [intPacked, valOk])
  cell _ := rfl

theorem PackedLaw.bool : PackedLaw boolPacked (inferInstance : Packed Bool 1) Value.bool Value.toBool where
  via := .bool
  inv v h := valOk_bool (by cases v <;> simp_all [boolPacked, valOk])
  cell _ := rfl

theorem PackedLaw.float (fmt : Zig.FloatFmt) :
    PackedLaw (floatPacked fmt) (inferInstance : Packed (Zig.Float fmt) fmt.width) (Value.float fmt)
      (Value.toFloat fmt) where
  via := .float fmt
  inv v h := by
    cases v with
    | float fmt' x =>
      simp only [floatPacked, beq_iff_eq] at h
      subst h
      simp [Value.toFloat]
    | _ => simp [floatPacked] at h
  cell _ := rfl

/-- An enum by the rule of its bits; `inv` is that of `Typed.enum`. -/
theorem PackedLaw.enum {E : Type} {name : String} {tag : TyId} {ex : Bool} {fields : Array (String × Int)} {s : Bool}
    {w : Nat} {i : Packed E w} {bits : E → BitVec w} {dec : BitVec w → E}
    (h : PackedVia (enumPacked s w ex fields) i (fun a => Value.int s w (bits a)))
    (inv : ∀ v, (valOk (.int s w) v && valOk (.enum name tag ex fields) v) = true →
      v = .int s w (bits (dec (v.toBV w)))) :
    PackedLaw (enumPacked s w ex fields) i (fun a => Value.int s w (bits a)) (fun v => dec (v.toBV w)) where
  via := h
  inv v hv := by
    cases v with
    | int s' w' x =>
      have hv' : (s' == s && w' == w && (!ex || (Value.int s' w' x).named fields)) = true := hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv'
      obtain ⟨⟨rfl, rfl⟩, hn⟩ := hv'
      exact inv _ (by
        show ((s' == s' && w' == w') && (!ex || (Value.int s' w' x).named fields)) = true
        simp only [beq_self_eq_true, Bool.true_and, hn])
    | _ => cases (hv : false = true)
  cell _ := rfl

/-! ## Fields -/

/-- The bits `x` of a field, after those of the fields before it (`none`: the first field). -/
def joinBits {n : Nat} : Option (BitVec n) → BitVec n → BitVec n
  | none, x => x
  | some a, x => a ||| x

/-- The same for the test of a field's bits. -/
def joinTest : Option Bool → Bool → Bool
  | none, x => x
  | some a, x => a && x

theorem getD_joinBits {n : Nat} (acc : Option (BitVec n)) (x : BitVec n) : acc.getD 0 ||| x = joinBits acc x := by
  cases acc <;> simp [joinBits]

theorem getD_joinTest (acc : Option Bool) (x : Bool) : (acc.getD true && x) = joinTest acc x := by
  cases acc <;> simp [joinTest]

/-- The parts of the fields' values, each at its first bit, joined to `acc` (`partBits`). -/
def foldParts (N : Nat) (offs : List (PackedDict × Nat)) (part : (d : PackedDict) → Value → BitVec d.bits)
    (vs : List Value) (acc : BitVec N) : BitVec N :=
  ((offs.zip vs).map fun ((d, o), x) => (part d x).setWidth N <<< o).foldl (· ||| ·) acc

/-- The fields with the dictionaries `ds`, from the bit `o` on, of a packed struct of `N` bits, as the product `τ` of
the generated fields: their values (`items`, `dec`), and their bits, determined bits, test and reading as the
generated instance writes them after the fields before them. -/
structure PackedFields {τ : Type} (N : Nat) (ds : List PackedDict) (o : Nat) (items : τ → List Value) (dec : Value → τ)
    (bits mask : Option (BitVec N) → τ → BitVec N) (test : Option Bool → BitVec N → Option Bool)
    (get : BitVec N → τ) : Prop where
  len : ∀ a, (items a).length = ds.length
  ok : ∀ a, ((ds.zip (items a)).all fun (d, x) => d.ok x) = true
  inv : ∀ vs, vs.length = ds.length → ((ds.zip vs).all fun (d, x) => d.ok x) = true → vs = items (dec (.ofList vs))
  cell : ∀ a, ∀ v ∈ items a, v.noCell = true
  bits : ∀ acc a, foldParts N (packedOffsets ds o) (fun d x => @Packed.toBits Value d.bits d.inst x) (items a)
    (acc.getD 0) = bits acc a
  mask : ∀ acc a, foldParts N (packedOffsets ds o) (fun d x => @Packed.mask Value d.bits d.inst x) (items a)
    (acc.getD 0) = mask acc a
  test : ∀ acc b, (acc.getD true && (packedOffsets ds o).all fun (d, o) => @Packed.validAt Value d.bits N d.inst b o) =
    (test acc b).getD true
  get : ∀ b, ((packedOffsets ds o).all fun (d, o) => @Packed.validAt Value d.bits N d.inst b o) = true →
    ((packedOffsets ds o).map fun (d, o) => @Packed.get Value d.bits N d.inst b o) = items (get b)

section
variable {E : Type} {d : PackedDict} {i : Packed E d.bits} {enc : E → Value} {dec : Value → E}

theorem PackedVia.valid_eq (h : PackedVia d i enc) (b : BitVec d.bits) : d.inst.valid b = i.valid b := by
  have := h.ofBits b
  simp only [Packed.ofBits?] at this
  cases h1 : d.inst.valid b <;> cases h2 : i.valid b <;> simp only [h1, h2] at this ⊢
  · cases congrArg ExceptT.run this
  · cases congrArg ExceptT.run this

theorem PackedVia.ofBits_eq (h : PackedVia d i enc) (b : BitVec d.bits) (hb : i.valid b = true) :
    d.inst.ofBits b = enc (i.ofBits b) := by
  have h' := h.ofBits b
  have hd := (h.valid_eq b).trans hb
  simp only [Packed.ofBits?, hb, hd, ↓reduceIte] at h'
  exact Except.ok.inj (Option.some.inj (congrArg ExceptT.run h'))

/-- The last field. `chk`: may its bits be no value (the generated instance then tests them)? -/
theorem PackedFields.last {N o : Nat} (chk : Bool) (h : PackedLaw d i enc dec)
    (hc : chk = false → ∀ b, i.valid b = true) :
    PackedFields N [d] o (fun a => [enc a]) (fun v => dec v.first)
      (fun acc a => joinBits acc ((i.toBits a).setWidth N <<< o))
      (fun acc a => joinBits acc ((i.mask a).setWidth N <<< o))
      (fun acc b => if chk then some (joinTest acc (@Packed.validAt E d.bits N i b o)) else acc)
      (fun b => @Packed.get E d.bits N i b o) where
  len _ := rfl
  ok a := by simp [h.via.ok a]
  inv vs hn hv := by
    match vs with
    | [v] => exact congrArg (· :: []) (h.inv v (by simpa using hv))
  cell a v hv := by rw [List.mem_singleton.1 hv]; exact h.cell a
  bits acc a := by simp only [foldParts, packedOffsets, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil, getD_joinBits, h.via.toBits]
  mask acc a := by simp only [foldParts, packedOffsets, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil, getD_joinBits, h.via.mask]
  test acc b := by
    simp only [packedOffsets, List.all_cons, List.all_nil, Bool.and_true, Packed.validAt, h.via.valid_eq]
    cases chk with
    | true => exact getD_joinTest ..
    | false => simp [hc rfl]
  get b hb := by
    simp only [packedOffsets, List.all_cons, List.all_nil, Bool.and_true, Packed.validAt, h.via.valid_eq] at hb
    exact congrArg (· :: []) (h.via.ofBits_eq _ hb)

/-- A field before others. -/
theorem PackedFields.cons {β : Type} {N o : Nat} {ds : List PackedDict} {items : β → List Value} {decs : Value → β}
    {bits mask : Option (BitVec N) → β → BitVec N} {test : Option Bool → BitVec N → Option Bool} {get : BitVec N → β}
    (chk : Bool) (h : PackedLaw d i enc dec) (hc : chk = false → ∀ b, i.valid b = true)
    (hs : PackedFields N ds (o + d.bits) items decs bits mask test get) :
    PackedFields N (d :: ds) o (fun p : E × β => enc p.1 :: items p.2) (fun v => (dec v.first, decs v.rest))
      (fun acc p => bits (some (joinBits acc ((i.toBits p.1).setWidth N <<< o))) p.2)
      (fun acc p => mask (some (joinBits acc ((i.mask p.1).setWidth N <<< o))) p.2)
      (fun acc b => test (if chk then some (joinTest acc (@Packed.validAt E d.bits N i b o)) else acc) b)
      (fun b => (@Packed.get E d.bits N i b o, get b)) where
  len a := congrArg (· + 1) (hs.len a.2)
  ok a := by simp only [List.zip_cons_cons, List.all_cons, h.via.ok, hs.ok, Bool.and_self]
  inv vs hn hv := by
    match vs with
    | v :: vs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hv
      exact congr (congrArg List.cons (h.inv v hv.1)) (hs.inv vs (Nat.succ.inj hn) hv.2)
  cell a v hv := by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.cell _
    · exact hs.cell _ _ hv
  bits acc a := by
    rw [← hs.bits]
    simp only [foldParts, packedOffsets, List.zip_cons_cons, List.map_cons, List.foldl_cons, getD_joinBits,
      h.via.toBits, Option.getD_some]
  mask acc a := by
    rw [← hs.mask]
    simp only [foldParts, packedOffsets, List.zip_cons_cons, List.map_cons, List.foldl_cons, getD_joinBits,
      h.via.mask, Option.getD_some]
  test acc b := by
    rw [← hs.test]
    simp only [packedOffsets, List.all_cons, Packed.validAt, h.via.valid_eq]
    cases chk with
    | true => simp only [↓reduceIte, Option.getD_some, ← getD_joinTest, Packed.validAt, Bool.and_assoc]
    | false => simp [hc rfl]
  get b hb := by
    simp only [packedOffsets, List.all_cons, Bool.and_eq_true] at hb
    have h1 : i.valid (b.extractLsb' o d.bits) = true := (h.via.valid_eq _).symm.trans hb.1
    exact congr (congrArg List.cons (h.via.ofBits_eq _ h1)) (hs.get b hb.2)

end

/-- Two readings with one test whose results agree. -/
theorem pure_or_illegal {α β : Type} {c c' : Bool} {x : β} {y : α} {g : α → β} (hc : c = c')
    (h : c = true → x = g y) : (if c = true then pure x else throw .illegal : Result β) =
      g <$> (if c' = true then pure y else throw .illegal : Result α) := by
  subst hc
  cases c with
  | true => exact congrArg pure (h rfl)
  | false => rfl

/-- A packed struct: the generated instance is that of its fields. -/
theorem PackedLaw.struct {σ τ : Type} {ds : List PackedDict} {i : Packed σ (structPacked ds).bits}
    {items : τ → List Value} {decs : Value → τ} {toFields : σ → τ} {ofFields : τ → σ}
    {bits mask : Option (BitVec (structPacked ds).bits) → τ → BitVec (structPacked ds).bits}
    {test : Option Bool → BitVec (structPacked ds).bits → Option Bool} {get : BitVec (structPacked ds).bits → τ}
    (hs : PackedFields (structPacked ds).bits ds 0 items decs bits mask test get)
    (hr : ∀ x, toFields (ofFields x) = x) (hto : ∀ a, i.toBits a = bits none (toFields a))
    (hm : ∀ a, i.mask a = if ds.all (·.det) then BitVec.allOnes _ else mask none (toFields a))
    (hv : ∀ b, i.valid b = (test none b).getD true) (hof : ∀ b, i.ofBits b = ofFields (get b)) :
    PackedLaw (structPacked ds) i (fun a => .ofList (items (toFields a))) (fun v => ofFields (decs v)) where
  via := {
    ok := fun a => by
      show (match (Value.ofList _).items? with | some xs => _ | none => false) = true
      rw [Value.items?_ofList]
      simp only [hs.len, hs.ok, beq_self_eq_true, Bool.and_self]
    toBits := fun a => by
      rw [hto, ← hs.bits]
      show ((List.map _ (List.zip _ ((Value.ofList _).items?.getD []))).foldl _ _) = _
      rw [Value.items?_ofList]; rfl
    mask := fun a => by
      rw [hm, ← hs.mask]
      show (if _ then _ else ((List.map _ (List.zip _ ((Value.ofList _).items?.getD []))).foldl _ _)) = _
      rw [Value.items?_ofList]; rfl
    ofBits := fun b => by
      have ht := (hs.test none b).trans (hv b).symm
      simp only [Option.getD_none, Bool.true_and] at ht
      exact pure_or_illegal ht fun h => by
        rw [hof, hr]
        exact congrArg Value.ofList (hs.get b h) }
  inv v h := by
    replace h : (match v.items? with
      | some xs => xs.length == ds.length && (ds.zip xs).all fun (d, x) => d.ok x
      | none => false) = true := h
    cases hi : v.items? with
    | none => rw [hi] at h; cases h
    | some vs =>
      rw [hi] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain rfl := ofList_of_items? hi
      simp only [hr]
      exact congrArg _ (hs.inv vs h.1 h.2)
  cell a := noCell_ofList (hs.cell _)

end Cert

/-! ## Values and memory -/

variable {f : Func} {n : Nat} {t : TyId}

/-- A packed struct: the values of its dictionary. -/
theorem Typed.packed {σ : Type} {name : String} {fields : Array (String × TyId)} {d : PackedDict}
    {i : Packed σ d.bits} {enc : σ → Value} {dec : Value → σ} (h : f.types[t]? = some (.struct name "packed" fields))
    (hd : packedStruct? f t = some d) (hl : Cert.PackedLaw d i enc dec) : Typed f (n + 1) t enc dec where
  ok_of {v} hv := by
    simp only [valOkIn, h, hd, beq_self_eq_true, ↓reduceIte, Option.any_some, Bool.and_eq_true]
    exact ⟨hv ▸ hl.via.ok _, hv ▸ hl.cell _⟩
  inv v hv := by
    simp only [valOkIn, h, hd, beq_self_eq_true, ↓reduceIte, Option.any_some, Bool.and_eq_true] at hv
    exact hl.inv v hv.1

/-- A constant that is written as its backing integer. -/
theorem Cert.PackedLaw.const {σ : Type} {d : PackedDict} {i : Packed σ d.bits} {enc : σ → Value} {dec : Value → σ}
    {n : Int} (hl : Cert.PackedLaw d i enc dec) (hd : packedVal? f t = some d) (hv : i.valid (litBV d.bits n) = true) :
    packedConst f t n = pure (enc (i.ofBits (litBV d.bits n))) := by
  simp only [packedConst, hd, hl.via.ofBits_eq _ hv]

/-- The bytes of a packed value, those of a NaN undefined, are the generated ones. -/
theorem packedImage_via {σ : Type} {d : PackedDict} {i : Packed σ d.bits} {enc : σ → Value}
    (h : Cert.PackedVia d i enc) (s : PackedStore) (a : σ) : packedImage s d (enc a) =
      if s.padFirst then Packed.encodeExt s.order a s.cap else Packed.encodeOf s.order a s.cap := by
  simp only [packedImage, Packed.encodeExt, Packed.encodeOf, Packed.bytes, h.toBits, h.mask]

/-- A packed struct in memory: its backing integer. -/
theorem Stored.packed {σ : Type} {name : String} {fields : Array (String × TyId)} {d : PackedDict}
    {i : Packed σ d.bits} {enc : σ → Value} {s : PackedStore} {g : Zig.Enc σ}
    (h : f.types[t]? = some (.struct name "packed" fields)) (he : packedEncOf f t (packable? f t) = some (packedEnc s d))
    (hv : Cert.PackedVia d i enc) (hsz : g.size = (backingEnc s d.bits).size)
    (hal : g.align = (backingEnc s d.bits).align)
    (henc : ∀ a, g.encode a = if d.det then (backingEnc s d.bits).encode (i.toBits a)
      else if s.padFirst then Packed.encodeExt s.order a s.cap else Packed.encodeOf s.order a s.cap)
    (hdec : ∀ bs, g.decode bs = (do
      let b ← (backingEnc s d.bits).decode bs
      @Packed.ofBits? σ d.bits i b)) :
    Stored f (n + 1) t enc g := by
  refine ⟨packedEnc s d, by simp only [encOf, h, he, beq_self_eq_true, ↓reduceIte], hsz.symm, hal.symm,
    fun a _ => ?_, fun bs => ?_⟩
  · show (if d.det then (backingEnc s d.bits).encode (d.inst.toBits (enc a)) else packedImage s d (enc a)) = _
    rw [henc, hv.toBits, packedImage_via hv]
  · show ((backingEnc s d.bits).decode bs >>= fun b => @Packed.ofBits? Value d.bits d.inst b) = _
    rw [hdec, map_bind]
    exact bind_congr fun b => hv.ofBits b

end Air2Lean.Sem
