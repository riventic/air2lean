import Air2Lean.SemView
import Air2Lean.SemFloat

/-!
# Struct values in certificates

The generated code holds a Zig struct in a Lean structure `S`, the AIR semantics in the aggregate of
its fields' values (`Value.aggCons`). A certificate (`Air2Lean/Certificate.lean`) relates the two by an
encoding `enc : S → Value` and a decoding `dec : Value → S`, both built field by field from those of the
fields' types. This file proves once, for every struct, what a certificate needs of them:

* `Typed f n t enc dec`: the values of the type `t` of `f` (`valOkIn`) are the encodings of their own
  decodings. So an argument of the AIR function is one of the generated function, and conversely.
* `Stored f n t enc e`: the memory dictionary of `t` (`encOf`) reads and writes the encodings as the
  generated dictionary `e` does the structures. A load and a store are then the generated ones
  (`Stored.loadEnc`, `Stored.storeEnc`).

A field is any type with both facts, a struct included. The fields of a structure are a right-nested
product `τ`, as in ZigLean's `Zig.Enc.record`; `TypedFields` and `StoredFields` go by its shape, with
the list of the fields' values as the encoding.
-/

namespace Air2Lean.Sem

open Zig

/-- The first field of an aggregate, and the aggregate of the others (`.void` for another value). -/
def Value.first : Value → Value
  | .aggCons v _ => v
  | _ => .void

def Value.rest : Value → Value
  | .aggCons _ t => t
  | _ => .void

/-- The decodings of an optional and an error union, by that of the payload (`Value.ofOpt`,
`Value.ofExcept`). -/
def Value.toOpt {α : Type} (d : Value → α) : Value → Option α
  | .optSome v => some (d v)
  | _ => none

def Value.toExcept {α : Type} (d : Value → α) : Value → Except Zig.ErrName α
  | .errOk v => .ok (d v)
  | .errErr n => .error n
  | _ => .error ""

theorem toOpt_some {α : Type} (d : Value → α) (v : Value) : (Value.optSome v).toOpt d = some (d v) := rfl
theorem toOpt_none {α : Type} (d : Value → α) : Value.optNone.toOpt d = none := rfl
theorem toExcept_ok {α : Type} (d : Value → α) (v : Value) : (Value.errOk v).toExcept d = .ok (d v) := rfl
theorem toExcept_error {α : Type} (d : Value → α) (n : Zig.ErrName) : (Value.errErr n).toExcept d = .error n := rfl

theorem toOpt_ofOpt {α : Type} {g : α → Value} {d : Value → α} (h : ∀ a, d (g a) = a) (o : Option α) :
    (Value.ofOpt g o).toOpt d = o := by cases o <;> simp [Value.ofOpt, Value.toOpt, h]

theorem toExcept_ofExcept {α : Type} {g : α → Value} {d : Value → α} (h : ∀ a, d (g a) = a)
    (e : Except Zig.ErrName α) : (Value.ofExcept g e).toExcept d = e := by
  cases e <;> simp [Value.ofExcept, Value.toExcept, h]

/-- An aggregate is the one of its items. -/
theorem ofList_of_items? : ∀ {v : Value} {vs : List Value}, v.items? = some vs → v = .ofList vs
  | .aggNil, vs, h => by cases h; rfl
  | .aggCons v t, vs, h => by
    simp only [Value.items?, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨ws, hw, rfl⟩ := h
    rw [ofList_of_items? hw]; rfl

theorem noCell_ofList : ∀ {vs : List Value}, (∀ v ∈ vs, v.noCell = true) → (Value.ofList vs).noCell = true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [Value.ofList, Value.noCell, h v (by simp), Bool.true_and]
    exact noCell_ofList fun w hw => h w (by simp [hw])

/-! ## Values of a type -/

/-- `enc` and `dec` relate the Lean type `α` to the type `t` of `f`, checked at the nesting `n`: the values
of the type are those that `enc` gives back from `dec`. An `a : α` that `dec` does not give back from `enc`
is none of them (a union of the generated code whose payload is not defined, `Air2Lean/SemUnion.lean`). -/
structure Typed {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (dec : Value → α) : Prop where
  ok_of : ∀ {v}, enc (dec v) = v → valOkIn f n t v = true
  inv : ∀ v, valOkIn f n t v = true → v = enc (dec v)

/-- `w` is the encoding of its decoding: the side condition of a certificate's rules on values of a type. Not
stated as the equation: `simp` proves that of pointer fields by unfolding alone and then rejects its own proof
(`rfl` up to definitions that are not reducible). -/
def Encodes {α : Type} (enc : α → Value) (dec : Value → α) (w : Value) : Prop := enc (dec w) = w

/-- Not a `rfl` rule, so that a proof that starts with it has the type `Encodes enc dec w`. -/
theorem encodes_eq {α : Type} (enc : α → Value) (dec : Value → α) (w : Value) :
    Encodes enc dec w = (enc (dec w) = w) := propext ⟨id, id⟩

theorem argsOk_cons_of {f : Func} {t : TyId} {ts : List TyId} {v : Value} {vs : List Value}
    (h : valOkIn f (f.types.size + 1) t v = true) (hs : argsOk f ts vs = true) : argsOk f (t :: ts) (v :: vs) = true := by
  rw [argsOk, h, hs]
  rfl

/-- The generated `!=` of two structures or optionals. -/
theorem Cert.not_beq {E : Type} [BEq E] (a b : E) : (!(a == b)) = (a != b) := rfl

/-- The values `vs` are of the types `ts`, one for one. -/
def fieldsOk (f : Func) (n : Nat) (ts : List TyId) (vs : List Value) : Bool :=
  vs.length == ts.length && (ts.zip vs).all fun (t, x) => valOkIn f n t x

theorem fieldsOk_cons {f : Func} {n : Nat} {t : TyId} {ts : List TyId} {v : Value} {vs : List Value} :
    fieldsOk f n (t :: ts) (v :: vs) = (valOkIn f n t v && fieldsOk f n ts vs) := by
  simp only [fieldsOk, List.length_cons, List.zip_cons_cons, List.all_cons]
  rw [show (vs.length + 1 == ts.length + 1) = (vs.length == ts.length) by simp]
  cases (vs.length == ts.length) <;> simp

/-- The same for the fields `ts` of a struct: `items` lists the fields' values, `dec` decodes the
aggregate of them. -/
structure TypedFields {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (items : τ → List Value)
    (dec : Value → τ) : Prop where
  ok_of : ∀ {vs}, items (dec (.ofList vs)) = vs → fieldsOk f n ts vs = true
  inv : ∀ vs, fieldsOk f n ts vs = true → vs = items (dec (.ofList vs))

variable {f : Func} {n : Nat} {t : TyId}

/-- A type whose values `valOk` checks alone. -/
theorem Typed.of_valOk {α : Type} {enc : α → Value} {dec : Value → α} {ty : Ty}
    (hin : ∀ v, valOkIn f (n + 1) t v = valOk ty v)
    (ok : ∀ a, valOk ty (enc a) = true) (inv : ∀ v, valOk ty v = true → v = enc (dec v)) :
    Typed f (n + 1) t enc dec :=
  ⟨fun {v} h => (hin v).trans (h ▸ ok (dec v)), fun v h => inv v ((hin v).symm.trans h)⟩

theorem Typed.int {s : Bool} {w : Nat} (h : f.types[t]? = some (.int s w)) :
    Typed f (n + 1) t (Value.int s w) (Value.toBV w) :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => by simp [valOk]) fun _ => valOk_int

theorem Typed.bool (h : f.types[t]? = some .bool) : Typed f (n + 1) t Value.bool Value.toBool :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => rfl) fun _ => valOk_bool

theorem Typed.float {w : Nat} {fmt : Zig.FloatFmt} (h : f.types[t]? = some (.float w))
    (hf : floatFmt? w = some fmt) : Typed f (n + 1) t (Value.float fmt) (Value.toFloat fmt) :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => by simp [valOk, hf])
    fun _ hv => valOk_float hv hf

theorem Typed.void (h : f.types[t]? = some .void) :
    Typed f (n + 1) t (fun _ : Unit => Value.void) fun _ => () :=
  .of_valOk (fun v => by simp only [valOkIn, h]) (fun _ => rfl) fun _ => valOk_void

theorem Typed.ptr {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hs : (size == "one" || size == "many" || size == "c") = true) :
    Typed f (n + 1) t Value.ptr Value.toPtr :=
  .of_valOk (ty := .ptr size c u)
    (fun v => by
      simp only [valOkIn, h]
      cases v <;> simp_all [sliceFits, valOk]
      rintro rfl; simp at hs) (fun _ => hs)
    fun v hv => by cases v <;> simp_all [valOk, Value.toPtr]

/-- A slice at 64-bit pointers: every length is a `usize` (`sliceFits`). -/
theorem Typed.slice {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr "slice" c u))
    (hw : f.dialect.ptrBytes = 8 := by rfl) : Typed f (n + 1) t Value.slice Value.toSlice :=
  .of_valOk (ty := .ptr "slice" c u)
    (fun v => by simp only [valOkIn, h]; cases v <;> simp [sliceFits, hw]) (fun _ => rfl)
    fun _ => valOk_slice

/-- An enum: its tag (`bits`), with the facts that a certificate states per enum. -/
theorem Typed.enum {E : Type} {name : String} {tag : TyId} {ex : Bool} {fields : Array (String × Int)}
    {s : Bool} {w : Nat} {bits : E → BitVec w} {dec : BitVec w → E}
    (h : f.types[t]? = some (.enum name tag ex fields)) (ht : f.types[tag]? = some (.int s w))
    (ok : ∀ e, valOk (.enum name tag ex fields) (.int s w (bits e)) = true)
    (inv : ∀ v, (valOk (.int s w) v && valOk (.enum name tag ex fields) v) = true →
      v = .int s w (bits (dec (v.toBV w)))) :
    Typed f (n + 1) t (fun e => Value.int s w (bits e)) fun v => dec (v.toBV w) where
  ok_of {v} hv := by
    rw [← hv]
    simp only [valOkIn, h, ht, Option.any_some, Bool.and_eq_true]
    exact ⟨by simp [valOk], ok _⟩
  inv v hv := by simp only [valOkIn, h, ht, Option.any_some] at hv; exact inv v hv

/-- An error of `anyerror` or an inferred set: any name. The Lean type `Zig.ErrName` has every name, so
a declared set has no such fact. -/
theorem Typed.err (h : f.types[t]? = some (.errorSet none)) :
    Typed f (n + 1) t Value.errName Value.toErr where
  ok_of {v} hv := by rw [← hv]; simp [valOkIn, h, errIn]
  inv v hv := by cases v <;> simp_all [valOkIn, valOk, Value.toErr]

theorem Typed.opt {α : Type} {c : TyId} {enc : α → Value} {dec : Value → α}
    (h : f.types[t]? = some (.optional c)) (hp : optTy f t = true) (hc : Typed f n c enc dec) :
    Typed f (n + 1) t (Value.ofOpt enc) (Value.toOpt dec) where
  ok_of {v} hv := by
    cases v <;> simp_all [valOkIn, Value.toOpt, Value.ofOpt]
    exact hc.ok_of hv
  inv v hv := by
    cases v <;> simp_all [valOkIn, valOk, Value.toOpt, Value.ofOpt]
    exact hc.inv _ hv

theorem Typed.errUnion {α : Type} {e c : TyId} {enc : α → Value} {dec : Value → α}
    (h : f.types[t]? = some (.errorUnion e c)) (he : f.types[e]? = some (.errorSet none))
    (hc : Typed f n c enc dec) :
    Typed f (n + 1) t (Value.ofExcept enc) (Value.toExcept dec) where
  ok_of {v} hv := by
    cases v <;> simp_all [valOkIn, Value.toExcept, Value.ofExcept, errIn]
    exact hc.ok_of hv
  inv v hv := by
    cases v <;> simp_all [valOkIn, valOk, Value.toExcept, Value.ofExcept]
    exact hc.inv _ hv

theorem TypedFields.nil : TypedFields f n [] (fun _ : Unit => []) fun _ => () where
  ok_of h := by subst h; rfl
  inv vs h := by cases vs <;> simp_all [fieldsOk]

theorem TypedFields.last {α : Type} {enc : α → Value} {dec : Value → α} (h : Typed f n t enc dec) :
    TypedFields f n [t] (fun a => [enc a]) (fun v => dec v.first) where
  ok_of {vs} hv := by
    match vs with
    | [] => cases hv
    | v :: vs =>
      obtain ⟨hv, rfl⟩ := List.cons.inj hv
      have hk : valOkIn f n t v = true := h.ok_of hv
      rw [fieldsOk_cons, hk]; rfl
  inv vs hv := by
    match vs with
    | [] => simp [fieldsOk] at hv
    | [v] =>
      rw [fieldsOk_cons, Bool.and_eq_true] at hv
      exact congrArg (· :: []) (h.inv v hv.1)
    | _ :: _ :: _ => simp [fieldsOk] at hv

theorem TypedFields.cons {α β : Type} {ts : List TyId} {enc : α → Value} {dec : Value → α}
    {items : β → List Value} {decs : Value → β} (h : Typed f n t enc dec) (hs : TypedFields f n ts items decs) :
    TypedFields f n (t :: ts) (fun p : α × β => enc p.1 :: items p.2)
      (fun v => (dec v.first, decs v.rest)) where
  ok_of {vs} hv := by
    match vs with
    | [] => cases hv
    | v :: vs =>
      obtain ⟨hv, hvs⟩ := List.cons.inj hv
      have hk : valOkIn f n t v = true := h.ok_of hv
      have hks : fieldsOk f n ts vs = true := hs.ok_of hvs
      rw [fieldsOk_cons, hk, hks]; rfl
  inv vs hv := by
    match vs with
    | [] => simp [fieldsOk] at hv
    | v :: vs =>
      rw [fieldsOk_cons, Bool.and_eq_true] at hv
      exact congr (congrArg List.cons (h.inv v hv.1)) (hs.inv vs hv.2)

/-- The value of a struct (not `packed`) is the aggregate of its decoded fields, when each list of field values is
(`hs`). -/
theorem struct_inv {σ τ : Type} {name layout : String} {fields : Array (String × TyId)}
    {items : τ → List Value} {decs : Value → τ} {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hto : ∀ x, toFields (ofFields x) = x)
    (hs : ∀ vs, fieldsOk f n (fields.toList.map (·.2)) vs = true → vs = items (decs (.ofList vs))) (v : Value)
    (hv : valOkIn f (n + 1) t v = true) : v = .ofList (items (toFields (ofFields (decs v)))) := by
  simp only [valOkIn, h, hl, Value.hasCount, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    Option.map_eq_some_iff] at hv
  obtain ⟨⟨vs, hi, hn⟩, ha⟩ := hv
  rw [hi, Option.getD_some] at ha
  obtain rfl := ofList_of_items? hi
  simp only [hto]
  refine congrArg _ (hs vs ?_)
  simp only [fieldsOk, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map]
  exact ⟨by simpa using hn, ha⟩

/-- A struct (not `packed`): the aggregate of its fields. -/
theorem Typed.struct {σ τ : Type} {name layout : String} {fields : Array (String × TyId)}
    {items : τ → List Value} {decs : Value → τ} {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hto : ∀ x, toFields (ofFields x) = x)
    (hs : TypedFields f n (fields.toList.map (·.2)) items decs) :
    Typed f (n + 1) t (fun a => .ofList (items (toFields a))) (fun v => ofFields (decs v)) where
  ok_of {v} hv := by
    obtain ⟨vs, rfl⟩ : ∃ vs, v = .ofList vs := ⟨_, hv.symm⟩
    rw [hto] at hv
    have hk := hs.ok_of (vs := vs) (Option.some.inj ((Value.items?_ofList _).symm.trans
      ((congrArg Value.items? hv).trans (Value.items?_ofList _))))
    simp only [fieldsOk, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map] at hk
    simp only [valOkIn, h, hl, Value.hasCount, Value.items?_ofList]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, hk.1, Option.getD_some, Bool.and_eq_true]
    exact ⟨by simp, hk.2⟩
  inv := struct_inv h hl hto hs.inv

/-! ## Values in memory -/

/-- The dictionary `d` of values reads and writes the encodings as `e` does `α`; writes only those with `ok`, the
values of the type. A tagged union of the generated code whose payload a retag left undefined is none, and its
bytes differ (`Air2Lean/SemUnion.lean`). -/
structure EncVia {α : Type} (ok : Value → Prop) (enc : α → Value) (d : Zig.Enc Value) (e : Zig.Enc α) : Prop where
  size : d.size = e.size
  align : d.align = e.align
  encode : ∀ a, ok (enc a) → d.encode (enc a) = e.encode a
  decode : ∀ bs, d.decode bs = enc <$> e.decode bs

/-- The dictionary that `E` gives the type `t` of `f`, at the nesting `n`, is `e` on encodings. `E` is `encOf` for values in
memory (`Stored`) and `reprEncOf` for a cast of a value's bytes (`Cert.ReprStored`). -/
def StoredBy {α : Type} (E : TyId → Option (Zig.Enc Value)) (f : Func) (n : Nat) (t : TyId) (enc : α → Value)
    (e : Zig.Enc α) : Prop :=
  ∃ d, E t = some d ∧ EncVia (valOkIn f n t · = true) enc d e

/-- The dictionary of the type `t` of `f` at the nesting `n` is `e` on encodings. -/
def Stored {α : Type} (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (e : Zig.Enc α) : Prop :=
  ∃ d, encOf f n t = some d ∧ EncVia (valOkIn f n t · = true) enc d e

theorem EncVia.of_via {α : Type} {ok : Value → Prop} {e : Zig.Enc α} {inj : α → Value} {proj : Value → Option α}
    (h : ∀ a, proj (inj a) = some a) : EncVia ok inj (encVia e inj proj) e where
  size := rfl
  align := rfl
  encode a _ := by
    show (match proj (inj a) with | some a => e.encode a | none => _) = _
    rw [h]
  decode _ := rfl

theorem Stored.of_via {α : Type} {e : Zig.Enc α} {inj : α → Value} {proj : Value → Option α}
    (hd : encOf f n t = some (encVia e inj proj)) (h : ∀ a, proj (inj a) = some a) : Stored f n t inj e :=
  ⟨_, hd, .of_via h⟩

theorem Stored.int {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)} (h : f.types[t]? = some (.int s w))
    (he : intEnc f s w = some e) : Stored f (n + 1) t (Value.int s w) e :=
  .of_via (by simp only [encOf, h, he, Option.map_some]; rfl) fun _ => by simp

theorem Stored.bool {e : Zig.Enc Bool} (h : f.types[t]? = some .bool) (he : boolEnc f = e) :
    Stored f (n + 1) t Value.bool e :=
  .of_via (by simp only [encOf, h, he]; rfl) fun _ => rfl

theorem Stored.void (h : f.types[t]? = some .void) :
    Stored f (n + 1) t (fun _ : Unit => Value.void) (inferInstance : Zig.Enc Unit) :=
  .of_via (by simp only [encOf, h]; rfl) fun _ => rfl

/-- A float in memory: the encoding of the profile's byte order, alignment cap and words. -/
theorem Stored.floatAt {w : Nat} {fmt : FloatFmt} (h : f.types[t]? = some (.float w)) (hf : floatFmt? w = some fmt)
    (hl : layoutOf f t = some ((floatEncAt f t fmt).size, (floatEncAt f t fmt).align)) :
    Stored f (n + 1) t (Value.float fmt) (floatEncAt f t fmt) :=
  .of_via (proj := floatLane fmt)
    (by simp only [encOf, h, hf, Option.bind_some, floatEnc, hl, beq_self_eq_true, ↓reduceIte])
    fun x => by simp [floatLane]

/-- At little endian and without a cap or words it is ZigLean's global instance. -/
theorem Stored.float {w : Nat} {fmt : FloatFmt} (h : f.types[t]? = some (.float w)) (hf : floatFmt? w = some fmt)
    (hl : (layoutOf f t == some (Zig.intSize fmt.width, Zig.intAlign fmt.width)) = true)
    (ho : byteOrder f = .little := by rfl)
    (hc : capBelow (f.layouts[t]?.getD {}).alignCap (Zig.intAlign fmt.width) = none := by rfl)
    (hw : (f.layouts[t]?.getD {}).floatWords = [] := by rfl) :
    Stored f (n + 1) t (Value.float fmt) (inferInstance : Zig.Enc (Zig.Float fmt)) := by
  have he : floatEncAt f t fmt = (inferInstance : Zig.Enc (Zig.Float fmt)) := by
    simp only [floatEncAt, ho, hc, hw]; rfl
  rw [← he]
  exact .floatAt h hf (by rw [he]; exact eq_of_beq hl)

/-! A pointer's dictionary is that of the profile's pointer width (`…At`, of any width). A 64-bit slice's is
that of the byte order (`…At`, of either), and a 32-bit one's is little-endian (`…32`): its value is the widened
slice. The certificates use the ones of 64-bit pointers (`hw`) and little endian (`ho`), ZigLean's global
instances. -/

theorem Stored.ptrAt {w : PtrWidth} {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = true) (hw : ptrWidth? f = some w) : Stored f (n + 1) t Value.ptr (Zig.ptrEnc w) :=
  .of_via (proj := ptrOf?) (by simp only [encOf, h, hp, ↓reduceIte]; exact ptrValEnc_of hw) fun _ => rfl

theorem Stored.ptr {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = true) (hw : ptrWidth? f = some .w64 := by rfl) :
    Stored f (n + 1) t Value.ptr (inferInstance : Zig.Enc Zig.Ptr) := by
  rw [← ptrEnc_w64]; exact .ptrAt h hp hw

/-- A pointer to bits or to a lane of a vector (`Func.placeTy`): the address of its host, in memory as any pointer. -/
theorem Stored.placePtrAt {w : PtrWidth} {t : TyId} (he : encOf f (n + 1) t = ptrValEnc f) (hw : ptrWidth? f = some w) :
    Stored f (n + 1) t Value.ptr (Zig.ptrEnc w) :=
  .of_via (proj := ptrOf?) (he.trans (ptrValEnc_of hw)) fun _ => rfl

theorem Stored.placePtr {t : TyId} (he : encOf f (n + 1) t = ptrValEnc f) (hw : ptrWidth? f = some .w64 := by rfl) :
    Stored f (n + 1) t Value.ptr (inferInstance : Zig.Enc Zig.Ptr) := by
  rw [← ptrEnc_w64]; exact .placePtrAt he hw

theorem Stored.sliceAt {o : Zig.ByteOrder} {size : String} {c : Bool} {u : TyId}
    (h : f.types[t]? = some (.ptr size c u)) (hp : f.plainPtr t = false) (hs : f.plainSlice t = true)
    (hw : ptrWidth? f = some .w64) (ho : byteOrder f = o) :
    Stored f (n + 1) t Value.slice (Zig.sliceEncOf o) :=
  .of_via (proj := sliceOf?)
    (by simp only [encOf, h, hp, hs, Bool.false_eq_true, ↓reduceIte, sliceValEnc, sliceEncBy, hw, ho]) fun _ => rfl

theorem Stored.slice32 {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = false) (hs : f.plainSlice t = true) (hw : ptrWidth? f = some .w32)
    (ho : byteOrder f = .little) :
    Stored f (n + 1) t (fun s => Value.slice (wideSlice s)) (Zig.sliceEnc .w32) :=
  .of_via (proj := fun v => (sliceOf? v).bind narrowSlice)
    (by simp only [encOf, h, hp, hs, Bool.false_eq_true, ↓reduceIte, sliceValEnc, sliceEncBy, hw, ho])
    narrowSlice_wideSlice

theorem Stored.slice {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = false) (hs : f.plainSlice t = true) (hw : ptrWidth? f = some .w64 := by rfl)
    (ho : byteOrder f = .little := by rfl) :
    Stored f (n + 1) t Value.slice (inferInstance : Zig.Enc Zig.Slice) := by
  rw [← sliceEncOf_little]; exact .sliceAt h hp hs hw ho

/-- A C or `allowzero` pointer: address zero is the zero bytes. -/
theorem Stored.nullPtrAt {w : PtrWidth} {size : String} {c : Bool} {u : TyId}
    (h : f.types[t]? = some (.ptr size c u)) (hp : f.plainPtr t = false) (hs : f.plainSlice t = false)
    (hn : f.nullPtr t = true) (hw : ptrWidth? f = some w) :
    Stored f (n + 1) t Value.ptr (Zig.nullablePtrEncOf w) :=
  .of_via (proj := ptrOf?)
    (by simp only [encOf, h, hp, hs, hn, Bool.false_eq_true, ↓reduceIte]; exact nullPtrEnc_of hw) fun _ => rfl

theorem Stored.nullPtr {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = false) (hs : f.plainSlice t = false) (hn : f.nullPtr t = true)
    (hw : ptrWidth? f = some .w64 := by rfl) : Stored f (n + 1) t Value.ptr Zig.nullablePtrEnc := by
  rw [← nullablePtrEncOf_w64]; exact .nullPtrAt h hp hs hn hw

theorem Stored.nullSliceAt {o : Zig.ByteOrder} {size : String} {c : Bool} {u : TyId}
    (h : f.types[t]? = some (.ptr size c u)) (hp : f.plainPtr t = false) (hs : f.plainSlice t = false)
    (hn : f.nullPtr t = false) (hz : f.nullSlice t = true) (hw : ptrWidth? f = some .w64)
    (ho : byteOrder f = o) : Stored f (n + 1) t Value.slice (Zig.nullableSliceEncAt o) :=
  .of_via (proj := sliceOf?)
    (by simp only [encOf, h, hp, hs, hn, hz, Bool.false_eq_true, ↓reduceIte, nullSliceEnc, sliceEncBy, hw, ho])
    fun _ => rfl

theorem Stored.nullSlice32 {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = false) (hs : f.plainSlice t = false) (hn : f.nullPtr t = false)
    (hz : f.nullSlice t = true) (hw : ptrWidth? f = some .w32) (ho : byteOrder f = .little) :
    Stored f (n + 1) t (fun s => Value.slice (wideSlice s)) (Zig.nullableSliceEncOf .w32) :=
  .of_via (proj := fun v => (sliceOf? v).bind narrowSlice)
    (by simp only [encOf, h, hp, hs, hn, hz, Bool.false_eq_true, ↓reduceIte, nullSliceEnc, sliceEncBy, hw, ho])
    narrowSlice_wideSlice

theorem Stored.nullSlice {size : String} {c : Bool} {u : TyId} (h : f.types[t]? = some (.ptr size c u))
    (hp : f.plainPtr t = false) (hs : f.plainSlice t = false) (hn : f.nullPtr t = false)
    (hz : f.nullSlice t = true) (hw : ptrWidth? f = some .w64 := by rfl)
    (ho : byteOrder f = .little := by rfl) : Stored f (n + 1) t Value.slice Zig.nullableSliceEnc := by
  rw [← nullableSliceEncAt_little]; exact .nullSliceAt h hp hs hn hz hw ho

/-- An exhaustive enum: its tag, whose decode finds the tag's value (`ofInt`). -/
theorem Stored.enum {E : Type} {name : String} {tag : TyId} {fields : Array (String × Int)} {s : Bool} {w : Nat}
    {e : Zig.Enc (BitVec w)} {g : Zig.Enc E} {bits : E → BitVec w} {dec : BitVec w → E} {ofInt : Int → Option E}
    {dflt : E} (h : f.types[t]? = some (.enum name tag true fields)) (ht : f.types[tag]? = some (.int s w))
    (he : intEnc f s w = some e) (hsz : g.size = e.size) (hal : g.align = e.align)
    (henc : ∀ v, g.encode v = e.encode (bits v))
    (hdec : ∀ bs, g.decode bs = (do
      let b ← e.decode bs
      match ofInt (Zig.val s b) with | some v => pure v | none => throw .illegal))
    (hnamed : ∀ b, (Value.int s w b).named fields = (ofInt (Zig.val s b)).isSome)
    (hd : ∀ b, dec b = (ofInt (Zig.val s b)).getD dflt)
    (inv : ∀ v, (valOk (.int s w) v && valOk (.enum name tag true fields) v) = true →
      v = .int s w (bits (dec (v.toBV w)))) :
    Stored f (n + 1) t (fun a => Value.int s w (bits a)) g := by
  refine ⟨enumEnc s w e true fields, by simp only [encOf, h, ht, he, Option.map_some], hsz.symm, hal.symm,
    fun a _ => ?_, fun bs => ?_⟩
  · show (if h : w = w then e.encode ((bits a).cast h) else _) = _
    rw [henc, dite_eq_left rfl]; rfl
  · show ((do let x ← e.decode bs
              if !true || (Value.int s w x).named fields then pure (.int s w x) else throw .illegal) : Zig.Result Value) = _
    rw [hdec, map_bind]
    refine congrArg _ (funext fun b => ?_)
    have hi := inv (.int s w b)
    simp only [hnamed, hd, Value.toBV, dite_true, valOk, BitVec.cast_eq] at hi ⊢
    cases ho : ofInt (Zig.val s b) with
    | none => simp
    | some a =>
      have hb : b = bits a := by simpa [ho] using hi
      simp [← hb]

/-- An open enum: its tag. -/
theorem Stored.openEnum {E : Type} {name : String} {tag : TyId} {fields : Array (String × Int)} {s : Bool} {w : Nat}
    {e : Zig.Enc (BitVec w)} {g : Zig.Enc E} {bits : E → BitVec w} {dec : BitVec w → E}
    (h : f.types[t]? = some (.enum name tag false fields)) (ht : f.types[tag]? = some (.int s w))
    (he : intEnc f s w = some e) (hsz : g.size = e.size) (hal : g.align = e.align)
    (henc : ∀ v, g.encode v = e.encode (bits v))
    (hdec : ∀ bs, g.decode bs = (do let b ← e.decode bs; pure (dec b))) (hd : ∀ b, bits (dec b) = b) :
    Stored f (n + 1) t (fun a => Value.int s w (bits a)) g := by
  refine ⟨enumEnc s w e false fields, by simp only [encOf, h, ht, he, Option.map_some], hsz.symm, hal.symm,
    fun a _ => ?_, fun bs => ?_⟩
  · show (if h : w = w then e.encode ((bits a).cast h) else _) = _
    rw [henc, dite_eq_left rfl]; rfl
  · show ((do let x ← e.decode bs
              if !false || (Value.int s w x).named fields then pure (.int s w x) else throw .illegal) : Zig.Result Value) = _
    rw [hdec, map_bind]
    exact congrArg _ (funext fun b => by simp [hd])

/-- The dictionary of an optional that is no pointer, over the payload's. -/
theorem EncVia.opt {α : Type} {ok : Value → Prop} {enc : α → Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    (hv : EncVia ok enc d e) :
    EncVia (fun | .optSome v => ok v | _ => True) (Value.ofOpt enc) (optEnc d) (Zig.Enc.optionWith e) := by
  refine ⟨?_, hv.align, fun a ha => ?_, fun bs => ?_⟩
  · show Zig.alignUp (d.size + 1) d.align = Zig.alignUp (e.size + 1) e.align
    rw [hv.size, hv.align]
  · cases a with
    | none =>
      show Zig.padTo (Zig.alignUp (d.size + 1) d.align) (Array.replicate d.size .undef ++ #[.int 0]) =
        Zig.padTo (Zig.alignUp (e.size + 1) e.align) (Array.replicate e.size .undef ++ #[.int 0])
      rw [hv.size, hv.align]
    | some a =>
      show Zig.padTo (Zig.alignUp (d.size + 1) d.align) (d.encode (enc a) ++ #[.int 1]) =
        Zig.padTo (Zig.alignUp (e.size + 1) e.align) (e.encode a ++ #[.int 1])
      rw [hv.size, hv.align, hv.encode a ha]
  · show (fun | none => .optNone | some v => .optSome v) <$> (match (bs[d.size]? : Option Zig.Byte) with
        | some (.int 0) => pure none
        | some (.int 1) => some <$> d.decode bs
        | some (.int _) => throw Zig.Error.illegal
        | _ => throw Zig.Error.unspecified : Zig.Result (Option Value)) =
      Value.ofOpt enc <$> (match (bs[e.size]? : Option Zig.Byte) with
        | some (.int 0) => pure none
        | some (.int 1) => some <$> e.decode bs
        | some (.int _) => throw Zig.Error.illegal
        | _ => throw Zig.Error.unspecified : Zig.Result (Option α))
    rw [hv.size, hv.decode]
    split <;> simp [Value.ofOpt]

/-- An optional whose payload is no pointer and no error set: the payload, then a flag byte. -/
theorem Stored.opt {α : Type} {c : TyId} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.optional c)) (hp : f.plainPtr c = false) (hs : f.plainSlice c = false)
    (he : (f.types[c]? matches some (.errorSet _)) = false) (ho : plainOpt f t = true) (hc : Stored f n c enc e) :
    Stored f (n + 1) t (Value.ofOpt enc) (Zig.Enc.optionWith e) := by
  obtain ⟨d, hd, hv⟩ := hc
  refine ⟨optEnc d, ?_, hv.opt.size, hv.opt.align, fun a ha => hv.opt.encode a ?_, hv.opt.decode⟩
  · simp only [encOf, h, optEncOf, hp, hs, ho, hd, Bool.false_eq_true, ↓reduceIte]
    exact ite_eq_right (Bool.eq_false_iff.mp he)
  · cases a with
    | none => trivial
    | some a => simp [valOkIn, h, Value.ofOpt] at ha; exact ha.2

/-- An optional plain pointer: `null` is address zero. -/
theorem Stored.optPtrAt {w : PtrWidth} {c : TyId} (h : f.types[t]? = some (.optional c)) (hp : f.plainPtr c = true)
    (hw : ptrWidth? f = some w) : Stored f (n + 1) t (Value.ofOpt Value.ptr) (Zig.optPtrEnc w) :=
  .of_via (proj := optProj ptrOf?) (by simp only [encOf, h, optEncOf, hp, ↓reduceIte]; exact optPtrEnc_of hw)
    fun a => by cases a <;> rfl

theorem Stored.optPtr {c : TyId} (h : f.types[t]? = some (.optional c)) (hp : f.plainPtr c = true)
    (hw : ptrWidth? f = some .w64 := by rfl) :
    Stored f (n + 1) t (Value.ofOpt Value.ptr) (inferInstance : Zig.Enc (Option Zig.Ptr)) := by
  rw [← optPtrEnc_w64]; exact .optPtrAt h hp hw

/-- An optional plain slice: `null` is an item pointer of address zero. -/
theorem Stored.optSliceAt {o : Zig.ByteOrder} {c : TyId} (h : f.types[t]? = some (.optional c))
    (hp : f.plainPtr c = false) (hs : f.plainSlice c = true) (hw : ptrWidth? f = some .w64)
    (ho : byteOrder f = o) : Stored f (n + 1) t (Value.ofOpt Value.slice) (Zig.optSliceEncOf o) :=
  .of_via (proj := optProj sliceOf?)
    (by simp only [encOf, h, optEncOf, hp, hs, Bool.false_eq_true, ↓reduceIte, optSliceEnc, hw, ho])
    fun a => by cases a <;> rfl

theorem Stored.optSlice32 {c : TyId} (h : f.types[t]? = some (.optional c)) (hp : f.plainPtr c = false)
    (hs : f.plainSlice c = true) (hw : ptrWidth? f = some .w32) (ho : byteOrder f = .little) :
    Stored f (n + 1) t (Value.ofOpt fun s => Value.slice (wideSlice s)) (Zig.optSliceEnc .w32) :=
  .of_via (proj := optProj fun v => (sliceOf? v).bind narrowSlice)
    (by simp only [encOf, h, optEncOf, hp, hs, Bool.false_eq_true, ↓reduceIte, optSliceEnc, hw, ho])
    fun
      | none => rfl
      | some s => congrArg (Option.map some) (narrowSlice_wideSlice s)

theorem Stored.optSlice {c : TyId} (h : f.types[t]? = some (.optional c)) (hp : f.plainPtr c = false)
    (hs : f.plainSlice c = true) (hw : ptrWidth? f = some .w64 := by rfl)
    (ho : byteOrder f = .little := by rfl) :
    Stored f (n + 1) t (Value.ofOpt Value.slice) (inferInstance : Zig.Enc (Option Zig.Slice)) := by
  rw [← optSliceEncOf_little]; exact .optSliceAt h hp hs hw ho

/-- The fields of the types `ts` at the offsets `offs`, stored as `ps` through the dictionaries that `E` gives their
types. -/
def FieldsBy {τ : Type} (E : TyId → Option (Zig.Enc Value)) (f : Func) (n : Nat) (ts : List TyId) (offs : List Nat)
    (items : τ → List Value) (ps : Zig.Enc.Parts τ) : Prop :=
  ∃ ds, ts.mapM E = some ds ∧
    (∀ a, fieldsOk f n ts (items a) = true →
      ((offs.zip ds).zip (items a)).map (fun (part, w) => (part.1, part.2.encode w)) = ps.parts a) ∧
    ∀ bs, ((offs.zip ds).mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1) =
      ps.decode bs fun a => pure (items a)

/-- The fields of the types `ts` at the offsets `offs`, stored as `ps`. -/
def StoredFields {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (offs : List Nat)
    (items : τ → List Value) (ps : Zig.Enc.Parts τ) : Prop :=
  FieldsBy (encOf f n) f n ts offs items ps

theorem EncVia.decodeAt {α : Type} {ok : Value → Prop} {enc : α → Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc d e)
    (bs : Array Zig.Byte) (o : Nat) :
    @Zig.Enc.decodeAt Value d bs o = enc <$> @Zig.Enc.decodeAt α e bs o := by
  simp only [Zig.Enc.decodeAt, h.size, h.decode]

/-- What a decode of fields passes on, it can pass on afterwards. -/
theorem parts_decode_map {τ σ ρ : Type} (g : σ → ρ) (ps : Zig.Enc.Parts τ) (bs : Array Zig.Byte)
    (k : τ → Zig.Result σ) : (ps.decode bs fun a => g <$> k a) = g <$> ps.decode bs k := by
  induction ps with
  | last off e => simp only [Zig.Enc.Parts.decode, map_bind]
  | cons off e rest ih => simp only [Zig.Enc.Parts.decode, map_bind, ih]

section
variable {E : TyId → Option (Zig.Enc Value)}

theorem FieldsBy.last {α : Type} {o : Nat} {enc : α → Value} {e : Zig.Enc α} (h : StoredBy E f n t enc e) :
    FieldsBy E f n [t] [o] (fun a => [enc a]) (.last o e) := by
  obtain ⟨d, hd, he⟩ := h
  refine ⟨[d], by simp [hd], fun a ha => ?_, fun bs => ?_⟩
  · rw [fieldsOk_cons, Bool.and_eq_true] at ha
    simp [he.encode a ha.1]
  simp [he.decodeAt]

theorem FieldsBy.cons {α β : Type} {ts : List TyId} {o : Nat} {offs : List Nat} {enc : α → Value}
    {e : Zig.Enc α} {items : β → List Value} {ps : Zig.Enc.Parts β} (h : StoredBy E f n t enc e)
    (hs : FieldsBy E f n ts offs items ps) :
    FieldsBy E f n (t :: ts) (o :: offs) (fun p : α × β => enc p.1 :: items p.2) (.cons o e ps) := by
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨ds, hds, henc, hdec⟩ := hs
  refine ⟨d :: ds, by simp [hd, hds], fun a ha => ?_, fun bs => ?_⟩
  · rw [fieldsOk_cons, Bool.and_eq_true] at ha
    simp [he.encode a.1 ha.1, henc a.2 ha.2]
  simp only [List.zip_cons_cons, List.mapM_cons, he.decodeAt, hdec, Zig.Enc.Parts.decode, bind_map_left]
  refine congrArg _ (funext fun a => ?_)
  rw [← map_eq_pure_bind, ← parts_decode_map]
  simp only [map_pure]

end

theorem StoredFields.last {α : Type} {o : Nat} {enc : α → Value} {e : Zig.Enc α} (h : Stored f n t enc e) :
    StoredFields f n [t] [o] (fun a => [enc a]) (.last o e) := FieldsBy.last h

theorem StoredFields.cons {α β : Type} {ts : List TyId} {o : Nat} {offs : List Nat} {enc : α → Value}
    {e : Zig.Enc α} {items : β → List Value} {ps : Zig.Enc.Parts β} (h : Stored f n t enc e)
    (hs : StoredFields f n ts offs items ps) :
    StoredFields f n (t :: ts) (o :: offs) (fun p : α × β => enc p.1 :: items p.2) (.cons o e ps) := FieldsBy.cons h hs

/-- The fields of a value of a struct type. -/
theorem fieldsOk_of_struct {name layout : String} {fields : Array (String × TyId)} {vs : List Value}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hv : valOkIn f (n + 1) t (.ofList vs) = true) : fieldsOk f n (fields.toList.map (·.2)) vs = true := by
  simp only [valOkIn, h, hl, Value.hasCount, Value.items?_ofList, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, Option.map_some, Option.some.injEq, Option.getD_some] at hv
  simp only [fieldsOk, Bool.and_eq_true, beq_iff_eq, List.length_map, List.zip_map_left, List.all_map]
  exact ⟨by simpa using hv.1, hv.2⟩

/-- A struct (not `packed`) with fields through the dictionaries that `E` gives these: ZigLean's record of them. -/
theorem FieldsBy.struct {E : TyId → Option (Zig.Enc Value)} {σ τ : Type} {name layout : String}
    {fields : Array (String × TyId)} {l : Layout} {size align : Nat} {items : τ → List Value} {ps : Zig.Enc.Parts τ}
    {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hly : f.layouts[t]? = some l) (hsz : l.size = some size) (hal : l.align = some align)
    (hof : (l.offsets.size == fields.size) = true) (hto : ∀ x, toFields (ofFields x) = x)
    (hs : FieldsBy E f n (fields.toList.map (·.2)) l.offsets.toList items ps) :
    ∃ d, structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => E ft.2) = some d ∧
      EncVia (valOkIn f (n + 1) t · = true) (fun a => .ofList (items (toFields a))) d
        (Zig.Enc.record size align toFields ofFields ps) := by
  obtain ⟨ds, hds, henc, hdec⟩ := hs
  refine ⟨structEnc size align (l.offsets.toList.zip ds), ?_, rfl, rfl, fun a ha => ?_, fun bs => ?_⟩
  · have hds' : (fields.toList.mapM fun ft => E ft.2) = some ds := by
      rw [← hds]; simp [Function.comp_def]
    simp only [↓reduceIte, hds', structEncOf, hly, hsz, hal, hof]
  · show (match (Value.ofList _).items? with | some vs => Zig.Enc.fields _ _ | none => _) = Zig.Enc.fields _ _
    rw [Value.items?_ofList]
    exact congrArg _ (henc _ (fieldsOk_of_struct h hl ha))
  · show (do pure (Value.ofList (← List.mapM _ _))) = _ <$> ps.decode bs _
    rw [hdec, ← map_eq_pure_bind, ← parts_decode_map, ← parts_decode_map]
    simp only [map_pure, hto]

/-- A struct (not `packed`) with fields: ZigLean's record of its fields. -/
theorem Stored.struct {σ τ : Type} {name layout : String} {fields : Array (String × TyId)} {l : Layout}
    {size align : Nat} {items : τ → List Value} {ps : Zig.Enc.Parts τ} {toFields : σ → τ} {ofFields : τ → σ}
    (h : f.types[t]? = some (.struct name layout fields)) (hl : (layout == "packed") = false)
    (hly : f.layouts[t]? = some l) (hsz : l.size = some size) (hal : l.align = some align)
    (hof : (l.offsets.size == fields.size) = true) (hto : ∀ x, toFields (ofFields x) = x)
    (hs : StoredFields f n (fields.toList.map (·.2)) l.offsets.toList items ps) :
    Stored f (n + 1) t (fun a => .ofList (items (toFields a)))
      (Zig.Enc.record size align toFields ofFields ps) := by
  obtain ⟨d, hd, hv⟩ := FieldsBy.struct h hl hly hsz hal hof hto hs
  exact ⟨d, by simp only [encOf, h, hl, Bool.false_eq_true, ↓reduceIte]; exact hd, hv⟩

/-- A decode of loaded bytes through the dictionary of a type is the generated one. -/
theorem decodeLoad_via {α : Type} {ok : Value → Prop} {enc : α → Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc d e)
    (blocks : Array Zig.Block) (bs : Array Zig.Byte) :
    @Zig.decodeLoad Value d blocks bs = enc <$> @Zig.decodeLoad α e blocks bs := by
  have hr : ∀ bs, (d.decode bs : Zig.Result Value).run = (e.decode bs).run.map (·.map enc) := fun bs => by
    rw [h.decode, ExceptT.run_map]; rfl
  apply ExceptT.ext
  rw [ExceptT.run_map]
  simp only [Zig.decodeLoad, ExceptT.run_mk, hr]
  rw [Option.map_eq_map]
  rcases (e.decode bs : Zig.Result α).run with _ | ⟨x | x⟩
  · rfl
  · cases x <;> first | rfl | (simp only [Option.map_some, Except.map]; split <;> first | exact hr _ | rfl)
  · rfl

theorem EncVia.load {α : Type} {ok : Value → Prop} {enc : α → Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc d e)
    (al : Nat) (p : Zig.Ptr) : @Zig.load Value d al p = enc <$> @Zig.load α e al p := by
  unfold Zig.load
  rw [h.size, map_bind]
  refine congrArg _ (funext fun bs => ?_)
  rw [map_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [decodeLoad_via h]
  funext s
  simp

theorem Stored.loadEnc {α : Type} {enc : α → Value} {e : Zig.Enc α}
    (h : Stored f.noBody (f.types.size + 1) t enc e) (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t)
    (p : Zig.Ptr) (al : Nat) : Sem.loadEnc f t p al = enc <$> @Zig.load α e al p := by
  obtain ⟨d, hd, he⟩ := h
  simp only [Sem.loadEnc, hf, hd, he.load]

/-- The body of a function has no part in its values' types. -/
theorem valOkIn_noBody (f : Func) : ∀ n t v, valOkIn f.noBody n t v = valOkIn f n t v
  | 0, _, _ => rfl
  | n + 1, t, v => by
    have ih : valOkIn f.noBody n = valOkIn f n := funext fun t => funext fun v => valOkIn_noBody f n t v
    unfold valOkIn
    rw [ih]
    rfl

/-- A store of a value of the type (`hk`) that is the encoding of its decoding is the generated one. -/
theorem Stored.storeEnc_ok {α : Type} {enc : α → Value} {dec : Value → α} {e : Zig.Enc α}
    (h : Stored f.noBody (f.types.size + 1) t enc e) (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t)
    (p : Zig.Ptr) (al : Nat) {w : Value} (hw : enc (dec w) = w) (hk : valOkIn f (f.types.size + 1) t w = true) :
    Sem.storeEnc f (some t) p al w = @Zig.store α e al p (dec w) := by
  obtain ⟨d, hd, he⟩ := h
  have hb : d.encode w = e.encode (dec w) := by rw [← he.encode _ (by rw [hw, valOkIn_noBody, hk]), hw]
  simp only [Sem.storeEnc, hf, hd, valOkIn_noBody, hk, ↓reduceIte, Zig.store, hb]

theorem Stored.storeEnc {α : Type} {enc : α → Value} {dec : Value → α} {e : Zig.Enc α}
    (h : Stored f.noBody (f.types.size + 1) t enc e) (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t)
    (ht : Typed f (f.types.size + 1) t enc dec) (p : Zig.Ptr) (al : Nat) {w : Value} (hw : enc (dec w) = w) :
    Sem.storeEnc f (some t) p al w = @Zig.store α e al p (dec w) :=
  h.storeEnc_ok hf p al hw (ht.ok_of hw)

/-- A store of `undefined` through the dictionary of a type is the generated one. -/
theorem Stored.storeUndefEnc {α : Type} {enc : α → Value} {e : Zig.Enc α}
    (h : Stored f.noBody (f.types.size + 1) t enc e) (hf : Sem.encFor f t = encOf f.noBody (f.types.size + 1) t)
    (p : Zig.Ptr) (al : Nat) : Sem.storeUndefEnc f t p al = @Zig.storeUndef α e al p := by
  obtain ⟨d, hd, he⟩ := h
  simp only [Sem.storeUndefEnc, hf, hd, Zig.storeUndef, he.size]

/-- The dictionary through which a value of a type that is no integer, `bool` or plain pointer is loaded and
stored. -/
theorem encFor_dict (hu : untaggedUnion f t = false) (hd : hasDicts f = true)
    (hk : ((aggCount? f t).isSome || optTy f t || f.sliceTy t || f.nullPtr t || (enumTag? f t).isSome ||
      (floatTy? f t).isSome || unionTy f t || errTy f t) = true) :
    Sem.encFor f t = encOf f.noBody (f.types.size + 1) t := by
  simp only [Sem.encFor, hu, hd, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ## The certificates' simp set

A certificate unfolds a structure's encoding to the aggregate of its fields' values. -/

/-- Is `ty` a struct or a tuple? -/
def Ty.isRecord : Ty → Bool
  | .struct .. | .tuple _ => true
  | _ => false

/-- The premise is a test: a `simp` that has to solve `f.types[t]? = some (.struct ?name ?layout ?fields)` for the
type's parts fails. -/
theorem sentinelValue?_record (h : (f.types[t]?).any Ty.isRecord = true) : sentinelValue? f t = none := by
  cases ht : f.types[t]? with
  | none => simp only [sentinelValue?, arraySentinel?, ht, Option.join_none]
  | some ty =>
    rw [ht, Option.any_some] at h
    cases ty <;> first | exact absurd h Bool.false_ne_true | simp only [sentinelValue?, arraySentinel?, ht, Option.join_none]

/-- The first part of an aggregate. Its proof is not `rfl`, so a structure of pointers or `Bool`s decoded from
its encoding (`typed_<d>_ok`'s hypothesis) gets a proof whose type is the statement: `simp` takes no other. -/
theorem first_aggCons (a b : Value) : (Value.aggCons a b).first = a := by cases a <;> rfl

/-! A predicate of an optional's or error union's value, as one of its payload: without a hypothesis about
the payload, whose proof `simp` would have to find under a binder. -/

theorem noCell_ofOpt {α : Type} (g : α → Value) (o : Option α) :
    (Value.ofOpt g o).noCell = o.all fun a => (g a).noCell := by cases o <;> rfl

theorem noPtr_ofOpt {α : Type} (g : α → Value) (o : Option α) :
    (Value.ofOpt g o).noPtr = o.all fun a => (g a).noPtr := by cases o <;> rfl

theorem optAll_true {α : Type} (o : Option α) : (o.all fun _ => true) = true := by cases o <;> rfl

theorem noCell_ofExcept {α : Type} (g : α → Value) (e : Except Zig.ErrName α) :
    (Value.ofExcept g e).noCell = e.toOption.all fun a => (g a).noCell := by cases e <;> rfl

theorem noPtr_ofExcept {α : Type} (g : α → Value) (e : Except Zig.ErrName α) :
    (Value.ofExcept g e).noPtr = e.toOption.all fun a => (g a).noPtr := by cases e <;> rfl

/-- `valOk` of an optional's value, for any type, which `simp` may not know yet (`tyOf f t`). -/
theorem valOk_ofOpt {α : Type} (ty : Ty) (g : α → Value) (o : Option α) :
    valOk ty (Value.ofOpt g o) = ((ty matches .optional _) && o.all fun a => (g a).noCell) := by
  cases ty <;> cases o <;> first
    | rfl
    | (simp [valOk, Value.ofOpt, Value.hasCount, Value.items?]; done)
    | (rename_i tag _; cases tag <;> rfl)
    | (rename_i tag _ _; cases tag <;> rfl)

theorem valOk_ofExcept {α : Type} (ty : Ty) (g : α → Value) (x : Except Zig.ErrName α) :
    valOk ty (Value.ofExcept g x) = ((ty matches .errorUnion ..) && x.toOption.all fun a => (g a).noCell) := by
  cases ty <;> cases x <;> first
    | rfl
    | (simp [valOk, Value.ofExcept, Value.hasCount, Value.items?]; done)
    | (rename_i tag _; cases tag <;> rfl)
    | (rename_i tag _ _; cases tag <;> rfl)

/-- The arms of `storeAs` at an optional: its dictionary, whatever it holds. -/
theorem storeAs_ofOpt {α : Type} {motive : Type} (g : α → Value) (o : Option α)
    (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive) (bool : Bool → motive) (ptr : Zig.Ptr → motive)
    (other : Value → motive) :
    storeAs.match_1 (motive := fun _ => motive) (Value.ofOpt g o) int bool ptr other = other (Value.ofOpt g o) := by
  cases o <;> rfl

/-- As `storeAs_ofOpt`, at an error union. -/
theorem storeAs_ofExcept {α : Type} {motive : Type} (g : α → Value) (x : Except Zig.ErrName α)
    (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive) (bool : Bool → motive) (ptr : Zig.Ptr → motive)
    (other : Value → motive) :
    storeAs.match_1 (motive := fun _ => motive) (Value.ofExcept g x) int bool ptr other = other (Value.ofExcept g x) := by
  cases x <;> rfl

/-- The arms of `optCast` at an optional pointer of memory or of a register: the cast keeps it. -/
theorem optCast_ofOptPtr {motive : Type} (o : Option Zig.Ptr) (ptr : Zig.Ptr → motive) (slice : Zig.Slice → motive)
    (x : motive) (other : Value → motive) :
    optCast.match_1 (motive := fun _ => motive) (Value.ofOpt .ptr o) ptr slice (fun _ => x) (fun _ => x) (fun _ => x) other =
      x := by
  cases o <;> rfl

theorem optCast_ofOptSlice {motive : Type} (o : Option Zig.Slice) (ptr : Zig.Ptr → motive) (slice : Zig.Slice → motive)
    (x : motive) (other : Value → motive) :
    optCast.match_1 (motive := fun _ => motive) (Value.ofOpt .slice o) ptr slice (fun _ => x) (fun _ => x) (fun _ => x) other =
      x := by
  cases o <;> rfl

/-- `constAgg` at an array of parts as the certificate writes it. -/
theorem constAgg_agg (f : Func) (t : TyId) (elems : List Val) : constAgg f (.agg t elems.toArray) =
    if aggCount? f t == some elems.length then do pure (.ofList (← constAggs f elems))
    else groupInit f t elems.length := rfl

/-- `undefIn` at an array of parts as the certificate writes it. -/
theorem undefIn_agg (t : TyId) (elems : List Val) : undefIn (.agg t elems.toArray) = undefInAny elems := rfl

/-- `nanIn` at an array of parts as the certificate writes it. -/
theorem nanIn_agg (f : Func) (t : TyId) (elems : List Val) : nanIn f (.agg t elems.toArray) =
    match tyOf f t with
    | .struct _ layout _ => layout != "packed" && nanInAny f elems
    | .tuple _ | .array .. => nanInAny f elems
    | _ => false := rfl

/-! `ptrInit` and `sliceInit` with the offset and the length as the generated code writes them: integer literals
(`natCast_ofNat`, `litBV`). -/
theorem ptrInit_ptrConst (f : Func) (b : Nat → Option Nat) (t : TyId) (g off : Nat) : ptrInit f b (.ptrConst t g off) =
    if f.ptrTy t || f.placeTy t then (b g).map fun b => ⟨some b, (off : Int)⟩ else none := rfl
theorem ptrInit_ptrNull (f : Func) (b : Nat → Option Nat) (t : TyId) : ptrInit f b (.ptrNull t) =
    if f.nullPtr t then some Zig.Ptr.null else none := rfl
theorem ptrInit_ptrInt (f : Func) (b : Nat → Option Nat) (t : TyId) (addr : Nat) : ptrInit f b (.ptrInt t addr) =
    if f.ptrTy t then some ⟨none, (addr : Int)⟩ else none := rfl
theorem sliceInit_int (f : Func) (b : Nat → Option Nat) (t : TyId) (p : Val) (u : TyId) (n : Int) :
    sliceInit f b t p (.int u n) =
      if f.sliceTy t then (ptrInit f b p).map fun q => ⟨q, litBV 64 n⟩ else none := by
  rw [litBV_eq_ofInt]; rfl

theorem noBody_types (f : Func) : f.noBody.types = f.types := rfl
theorem noBody_layouts (f : Func) : f.noBody.layouts = f.layouts := rfl
theorem noBody_dialect (f : Func) : f.noBody.dialect = f.dialect := rfl
theorem noBody_globals (f : Func) : f.noBody.globals = f.globals := rfl

/-! A certificate has its own law for each array constant (`Certificate.arrayFacts`), which goes first: the
equations at a low priority, where the name of the definition would unfold it before its arguments are
simplified. -/
attribute [air_sem low] constAgg_agg constAgg.eq_1 constAgg.eq_2 constAgg.eq_3 constAgg.eq_4 constAgg.eq_5
  constAgg.eq_6 constAgg.eq_7 constAgg.eq_8 constAgg.eq_9 constAgg.eq_10 constAgg.eq_12 constAgg.eq_13
  constAgg.eq_14 constAgg.eq_15 constAgg.eq_16
-- `↓`: before `enc` and `dec` are unfolded in it.
attribute [air_sem ↓] encodes_eq
attribute [air_sem] valOk_ofOpt valOk_ofExcept
attribute [air_sem] undefIn_agg nanIn_agg ptrInit_ptrConst ptrInit_ptrNull ptrInit_ptrInt sliceInit_int globalBlock constOf noBody_globals constAggs noBody_types noBody_layouts noBody_dialect Value.first Value.rest Value.ofList Value.items? Value.hasCount Value.noCell Value.field
  toOpt_some toOpt_none toExcept_ok toExcept_error toOpt_ofOpt toExcept_ofExcept noCell_ofOpt noCell_ofExcept optAll_true storeAs_ofOpt storeAs_ofExcept optCast_ofOptPtr optCast_ofOptSlice structTy aggCount? initCount?
  sentinelValue?_record Ty.isRecord Option.toList_none List.append_nil Option.map_eq_map List.length_cons List.length_nil
  List.size_toArray Option.some_beq_some Nat.zero_add implies_true
attribute [air_sem ↓] first_aggCons
/-- An undefined struct in a register local, once a store sets a field of it (`Value.setPart`): the list of its
fields. A `@splat` keeps its `List.replicate`. -/
theorem replicate_undef_zero : List.replicate 0 Value.undef = [] := rfl
theorem replicate_undef_succ (n : Nat) : List.replicate (n + 1) Value.undef = .undef :: List.replicate n .undef := rfl
attribute [air_sem] replicate_undef_zero replicate_undef_succ List.map_toArray List.map_cons List.map_nil
  List.set_cons_zero List.set_cons_succ Option.filter_some

end Air2Lean.Sem
