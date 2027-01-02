import Air2Lean.SemTuple
import Air2Lean.SemRoundTrip

/-!
# Tuples in memory

The generated code stores a tuple through `Zig.Enc.tupleCons o₀ a (Zig.Enc.tupleCons o₁ b (Zig.Enc.tupleLast size align
o₂ c))` (`Emit.lean`'s `emitStorageEnc`), which writes its last field first; the AIR semantics through `structEnc`, which
writes the first one first. The two are the same bytes when the fields do not overlap. That needs the sizes of the
encodings: `sizedTy` (`Air2Lean/SemTuple.lean`) is the check, `encOf_sized` says that a dictionary of a checked type
gives every value as many bytes as the type has.

* `TupleParts`: the fields' dictionaries (`StoredFields`) with the sizes of their encodings.
* `Stored.tuple`: a tuple with fields.
-/

namespace Air2Lean.Sem

/-! ## The size of an encoding -/

/-- Every value has as many bytes as the type (of a value of another type they are undefined). -/
def Sized {α : Type} (e : Zig.Enc α) : Prop := ∀ a, (e.encode a).size = e.size

theorem Sized.of_lawful {α : Type} {e : Zig.Enc α} (h : @Zig.LawfulEnc α e) : Sized e :=
  @Zig.LawfulEnc.size_encode α e h

theorem Sized.via {α : Type} {e : Zig.Enc α} (h : Sized e) (inj : α → Value) (proj : Value → Option α) :
    Sized (encVia e inj proj) := by
  intro v
  show (match proj v with | some a => e.encode a | none => Array.replicate e.size .undef).size = e.size
  split
  · exact h _
  · exact Array.size_replicate ..

theorem Sized.enum {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)} (h : Sized e) (ex : Bool)
    (fields : Array (String × Int)) : Sized (enumEnc s w e ex fields) := by
  intro v
  show (match v with
    | .int _ w' x => if h : w' = w then e.encode (x.cast h) else Array.replicate e.size .undef
    | _ => Array.replicate e.size .undef).size = e.size
  split
  · split
    · exact h _
    · exact Array.size_replicate ..
  · exact Array.size_replicate ..

theorem Sized.array {e : Zig.Enc Value} (h : Sized e) (n : Nat) : Sized (arrayEnc n e) := by
  refine Sized.via (fun v => ?_) _ _
  letI := e
  exact Zig.vector_size_encode_of v fun x _ => h x

theorem Sized.option {α : Type} {e : Zig.Enc α} (h : Sized e) : Sized (Zig.Enc.optionWith e) := by
  -- The size of an optional's bytes does not depend on how its payload is decoded.
  intro o
  cases o with
  | none =>
    exact (Zig.Enc.ReadsBack.option_none (D := Zig.Enc.optionWith e) (D' := Zig.Enc.optionWith e) rfl rfl).size_encode
  | some a =>
    let e' : Zig.Enc α := { size := e.size, align := e.align, encode := e.encode, decode := fun _ => pure a }
    haveI : @Zig.PrefixDecode α e' := @Zig.PrefixDecode.mk α e' fun _ _ => rfl
    exact (Zig.Enc.ReadsBack.option_some (D := Zig.Enc.optionWith e) (D' := Zig.Enc.optionWith e') (e := e) (e' := e')
      rfl rfl ⟨h a, rfl⟩).size_encode

theorem Sized.errorUnionWithW {α : Type} {e : Zig.Enc α} (h : Sized e) (b : Nat) :
    Sized (Zig.Enc.errorUnionWithW b e) := by
  obtain ⟨h1, h2, _⟩ := Zig.errUnionW_bounds b e.size e.align
  have hc (o : Option Zig.ErrName) : (Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b e.size e.align) Zig.Byte.undef)
      (Zig.errUnionOffsetsW b e.size e.align).1 (Zig.errBytesW b o)).size = Zig.errUnionSizeW b e.size e.align := by
    rw [Zig.writeBytes_size _ _ _ (by rw [Array.size_replicate, Zig.errBytesW_size]; exact h1), Array.size_replicate]
  intro w
  cases w with
  | error x => exact hc (some x)
  | ok a =>
    have hw : ∀ bs : Array Zig.Byte, bs.size = Zig.errUnionSizeW b e.size e.align →
        (Zig.writeBytes bs (Zig.errUnionOffsetsW b e.size e.align).2 (e.encode a)).size =
          Zig.errUnionSizeW b e.size e.align := fun bs hs => by
      rw [Zig.writeBytes_size _ _ _ (by rw [hs, h a]; exact h2), hs]
    exact hw _ (hc none)

theorem Sized.errUnion {e : Zig.Enc Value} (h : Sized e) (b : Nat) (d : Option Zig.ErrorDomain) :
    Sized (errUnionEnc b d e) := by
  refine Sized.via (e := match d with
    | some d => Zig.errorUnionEncW b d e
    | none => Zig.Enc.errorUnionWithW b e) ?_ _ _
  cases d with
  | none => exact h.errorUnionWithW b
  | some d =>
    intro w
    cases w with
    | ok a => exact h.errorUnionWithW b (.ok a)
    | error x =>
      show (if d.names.contains x then (Zig.Enc.errorUnionWithW b e).encode (.error x)
        else Array.replicate (Zig.Enc.errorUnionWithW b e).size .undef).size = _
      split
      · exact h.errorUnionWithW b (.error x)
      · exact Array.size_replicate ..

/-- A struct or tuple whose fields are inside its size. -/
theorem Sized.structEnc {size align : Nat} {parts : List (Nat × Zig.Enc Value)} (h : ∀ p ∈ parts, Sized p.2)
    (hf : ∀ p ∈ parts, p.1 + p.2.size ≤ size) : Sized (structEnc size align parts) := by
  intro v
  show (match v.items? with
    | some vs => Zig.Enc.fields size ((parts.zip vs).map fun x : (Nat × Zig.Enc Value) × Value => (x.1.1, x.1.2.encode x.2))
    | none => Array.replicate size .undef).size = size
  split
  · rw [Zig.fields_eq]
    refine Zig.foldl_write_size _ _ (Array.size_replicate ..) fun x hx => ?_
    obtain ⟨⟨p, w⟩, hp, rfl⟩ := List.mem_map.1 hx
    have hp := (List.of_mem_zip hp).1
    show p.1 + (p.2.encode w).size ≤ size
    rw [h p hp w]
    exact hf p hp
  · exact Array.size_replicate ..

theorem Sized.unionEnc {size align to po : Nat} {te : Zig.Enc Value} {parts : List (Value × Zig.Enc Value)}
    (ht : Sized te) (hp : ∀ p ∈ parts, Sized p.2) (hto : to + te.size ≤ size)
    (hpo : ∀ p ∈ parts, po + p.2.size ≤ size) : Sized (unionEnc size align to po te parts) := by
  intro v
  show (match v.items? with
    | some [tag, _] => match parts.find? (fun p : Value × Zig.Enc Value => p.1 == tag) with
      | some (_, e) => (Sem.structEnc size align [(to, te), (po, e)]).encode v
      | none => Array.replicate size .undef
    | _ => Array.replicate size .undef).size = size
  split
  · split
    · next heq =>
      have hm := List.mem_of_find?_eq_some heq
      refine Sized.structEnc (align := align) (fun p h => ?_) (fun p h => ?_) v
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
      · exact ht
      · exact hp _ hm
      · exact hto
      · exact hpo _ hm
    · exact Array.size_replicate ..
  · exact Array.size_replicate ..

/-! ## The size of an encoding, by type -/

theorem sized_structEncOf {l : Option Layout} {n : Nat} {encs : Option (List (Zig.Enc Value))} {d : Zig.Enc Value}
    (hd : structEncOf l n encs = some d) (h : ∀ es, encs = some es → ∀ e ∈ es, Sized e)
    (hf : fieldsFit l encs = true) : Sized d := by
  unfold structEncOf at hd
  split at hd
  · next l encs =>
    split at hd
    · next size align hs _ =>
      split at hd
      · cases hd
        simp only [fieldsFit, Option.bind_some, hs, List.all_eq_true, decide_eq_true_eq] at hf
        exact .structEnc (fun p hp => h _ rfl _ (List.of_mem_zip hp).2) hf
      · cases hd
    · cases hd
  · cases hd

theorem sized_unionEncOf {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    {parts : Option (List (Value × Zig.Enc Value))} {d : Zig.Enc Value} (hd : unionEncOf te offs l parts = some d)
    (ht : ∀ e, te = some e → Sized e) (h : ∀ ps, parts = some ps → ∀ p ∈ ps, Sized p.2)
    (hf : altsFit te offs l parts = true) : Sized d := by
  unfold unionEncOf at hd
  split at hd
  · cases hd
    simp only [altsFit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    exact .unionEnc (ht _ rfl) (h _ rfl) hf.1 hf.2
  · split at hd
    · next hz =>
      cases hd
      have hz := eq_of_beq hz
      subst hz
      -- The tag has no byte, and the field fills the union.
      refine .unionEnc (Sized.via (e := (inferInstance : Zig.Enc Unit)) (fun _ => rfl) _ _) (h _ rfl) (Nat.zero_le _)
        fun p hp => ?_
      obtain rfl := List.mem_singleton.1 hp
      exact Nat.le_of_eq (Nat.zero_add _)
    · cases hd
  · cases hd

theorem sized_sliceEncBy {f : Func} {e64 : Zig.ByteOrder → Zig.Enc Zig.Slice} {e32 : Zig.Enc Zig.Slice32}
    (h64 : ∀ o, Sized (e64 o)) (h32 : Sized e32) {d : Zig.Enc Value} (hd : sliceEncBy f e64 e32 = some d) : Sized d := by
  unfold sliceEncBy at hd
  split at hd <;> cases hd
  · exact (h64 _).via _ _
  · exact h32.via _ _

theorem sized_ptr {f : Func} {d : Zig.Enc Value} (hd : ptrValEnc f = some d) : Sized d := by
  obtain ⟨w, rfl⟩ := ptrValEnc_some hd
  exact (Sized.of_lawful (ptrEnc_lawful w)).via _ _

theorem sized_optEncOf {f : Func} {t c : TyId} {e : Option (Zig.Enc Value)} {d : Zig.Enc Value}
    (hd : optEncOf f t c e = some d) (h : ∀ e', e = some e' → Sized e') : Sized d := by
  unfold optEncOf at hd
  split at hd
  · obtain ⟨w, rfl⟩ := optPtrEnc_some hd
    refine Sized.via (fun o => ?_) _ _
    cases o with
    | none => exact Array.size_replicate ..
    | some p => exact Zig.ptrFrags_size w p
  split at hd
  · unfold optSliceEnc at hd
    split at hd <;> cases hd
    · exact (Sized.of_lawful (Zig.optSliceEncOf_lawful _)).via _ _
    · exact (Sized.of_lawful (Zig.optSliceEnc_lawful .w32)).via _ _
  repeat' split at hd
  all_goals first
    | (cases hd; done)
    | (cases hd; exact (h _ rfl).option.via _ _)
    | (cases hd
       exact Sized.via (e := (inferInstance : Zig.Enc (Option Empty))) (fun | none => rfl | some x => x.elim) _ _)
    | (obtain ⟨⟨b, dom⟩, _, rfl⟩ := Option.map_eq_some_iff.1 hd
       exact Sized.via (Zig.optionalErrorEncW_size_encode b dom) _ _)

/-- **The size of an encoding.** -/
theorem encOf_sized (f : Func) : ∀ (n : Nat) (t : TyId) {d : Zig.Enc Value}, sizedTy f n t = true →
    encOf f n t = some d → Sized d
  | 0, _, _, _, hd => by cases hd
  | n + 1, t, d, hs, hd => by
    have ih := encOf_sized f n
    have hfields : ∀ {κ : Type} (ts : List κ) (g : κ → TyId), (ts.all fun x => sizedTy f n (g x)) = true →
        ∀ es, (ts.mapM fun x => encOf f n (g x)) = some es → ∀ e ∈ es, Sized e := by
      intro κ ts g h es hes e he
      obtain ⟨x, hx, hg⟩ := Option.mapM_mem _ _ es hes e he
      exact ih _ (List.all_eq_true.1 h x hx) hg
    unfold sizedTy at hs
    unfold encOf at hd
    split at hd
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
      exact (Sized.of_lawful (intEnc_lawful he)).via _ _
    · obtain ⟨fmt, _, hd⟩ := Option.bind_eq_some_iff.1 hd
      unfold floatEnc at hd
      dsimp only at hd
      split at hd <;> cases hd
      exact Sized.via (fun x => Zig.floatEncOf_size_encode_words _ fmt x _ _) _ _
    · cases hd
      exact (Sized.of_lawful (boolEnc_lawful f)).via _ _
    · cases hd
      exact Sized.via (fun _ => rfl) _ _
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 hd
      exact (Sized.of_lawful (Zig.threadEnc_lawful w)).via _ _
    · split at hd <;> cases hd
      exact (Sized.of_lawful (inferInstance : Zig.LawfulEnc Zig.Io)).via _ _
    · split at hd <;> cases hd
      exact (Sized.of_lawful (inferInstance : Zig.LawfulEnc Zig.IoGroup)).via _ _
    · split at hd
      · exact sized_ptr hd
      split at hd
      · exact sized_sliceEncBy (e64 := Zig.sliceEncOf) (fun o => .of_lawful (Zig.sliceEncOf_lawful o))
          (.of_lawful (inferInstanceAs (Zig.LawfulEnc Zig.Slice32))) hd
      split at hd
      · obtain ⟨w, rfl⟩ := nullPtrEnc_some hd
        exact (Sized.of_lawful (Zig.nullablePtrEncOf_lawful w)).via _ _
      split at hd
      · exact sized_sliceEncBy (e64 := Zig.nullableSliceEncAt) (fun o => .of_lawful (Zig.nullableSliceEncAt_lawful o))
          (.of_lawful (Zig.nullableSliceEncOf_lawful .w32)) hd
      split at hd
      · exact sized_ptr hd
      · cases hd
    · next ht =>
      simp only [ht] at hs
      exact sized_optEncOf hd fun _ he => ih _ hs he
    · next ht =>
      simp only [ht] at hs
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
      exact (ih _ hs he).array _
    · next ht => simp only [ht, Bool.false_eq_true] at hs
    · next ht =>
      simp only [ht] at hs
      split at hd
      · next hp =>
        rw [ite_eq_left hp] at hs
        unfold packedEncOf at hd
        split at hd
        · next p _ _ hp _ =>
          dsimp only at hd
          split at hd <;> cases hd
          rw [hp, Option.all_some] at hs
          exact fun v => (packedEnc_det _ hs v).1
        · cases hd
      · next hp =>
        rw [ite_eq_right hp, Bool.and_eq_true] at hs
        exact sized_structEncOf hd (hfields _ (fun ft : String × TyId => ft.2) hs.1) hs.2
    · next ht =>
      simp only [ht, Bool.and_eq_true] at hs
      exact sized_structEncOf hd (hfields _ id hs.1) hs.2
    · split at hd
      · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
        exact (Sized.of_lawful (intEnc_lawful he)).enum _ _
      · cases hd
    · next ht =>
      simp only [ht, Bool.and_eq_true, List.all_eq_true] at hs
      split at hd
      · refine sized_unionEncOf hd (fun _ he => ih _ hs.1.1 he) (fun ps hps p hp => ?_) hs.2
        obtain ⟨⟨⟨nm, ft⟩, k⟩, hm, hft⟩ := Option.mapM_mem _ _ ps hps p hp
        obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
        obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
        exact ih _ (hs.1.2 (nm, ft) (Array.mem_toList_iff.2 (mem_of_unionParts hm))) he''
      · cases hd
    · next ht => simp only [ht, Bool.false_eq_true] at hs
    · unfold errSetEncOf at hd
      split at hd
      · split at hd <;> cases hd
        exact Sized.via (Zig.errorEncW_size_encode _ _) _ _
      · cases hd
    · next ht =>
      simp only [ht] at hs
      unfold errUnionEncOf at hd
      split at hd
      · next e _ he =>
        split at hd <;> cases hd
        refine Sized.errUnion ?_ _ _
        rcases payloadOrNever_some he with he | rfl
        · exact ih _ hs he
        · exact Sized.via (fun x => x.elim) _ _
      · cases hd
    · next ht => simp only [ht, Bool.false_eq_true] at hs
    · cases hd

/-! ## The generated dictionary of a tuple -/

/-- The dictionary of a tuple of `size` bytes from its fields', as `emitStorageEnc` builds it. -/
@[instance_reducible] def tupleEnc (size align : Nat) : {τ : Type} → Zig.Enc.Parts τ → Zig.Enc τ
  | _, .last off e => Zig.Enc.tupleLast size align off e
  | _, .cons off e rest => Zig.Enc.tupleCons off e (tupleEnc size align rest)

theorem tupleEnc_size (size align : Nat) {τ : Type} (ps : Zig.Enc.Parts τ) : (tupleEnc size align ps).size = size := by
  induction ps with
  | last => rfl
  | cons _ _ _ ih => exact ih

theorem tupleEnc_align (size align : Nat) {τ : Type} (ps : Zig.Enc.Parts τ) : (tupleEnc size align ps).align = align := by
  induction ps with
  | last => rfl
  | cons _ _ _ ih => exact ih

theorem tupleEnc_decode (size align : Nat) {τ σ : Type} (ps : Zig.Enc.Parts τ) (bs : Array Zig.Byte)
    (k : τ → Zig.Result σ) : ps.decode bs k = (tupleEnc size align ps).decode bs >>= k := by
  induction ps with
  | last off e => rfl
  | cons off e rest ih =>
    simp only [Zig.Enc.Parts.decode, ih]
    show _ = (@Zig.Enc.decodeAt _ e bs off >>= fun a => (tupleEnc size align rest).decode bs >>= fun b => pure (a, b)) >>= k
    simp only [bind_assoc, pure_bind]

/-- Two writes that do not overlap commute. -/
theorem writeBytes_comm {a x y : Array Zig.Byte} {o p : Nat} (hx : o + x.size ≤ a.size) (hy : p + y.size ≤ a.size)
    (h : o + x.size ≤ p ∨ p + y.size ≤ o) :
    Zig.writeBytes (Zig.writeBytes a o x) p y = Zig.writeBytes (Zig.writeBytes a p y) o x := by
  have hsx := Zig.writeBytes_size a o x hx
  have hsy := Zig.writeBytes_size a p y hy
  apply Array.ext_getElem?
  intro i
  rw [Zig.writeBytes_getElem? _ _ _ (by omega), Zig.writeBytes_getElem? _ _ _ hx,
    Zig.writeBytes_getElem? _ _ _ (by omega), Zig.writeBytes_getElem? _ _ _ hy]
  repeat' split
  all_goals first | rfl | omega

/-- A write before the others that do not overlap it is one after them. -/
theorem foldl_write_comm {N : Nat} {x : Nat × Array Zig.Byte} : ∀ (parts : List (Nat × Array Zig.Byte))
    (a : Array Zig.Byte), a.size = N → x.1 + x.2.size ≤ N → (∀ y ∈ parts, y.1 + y.2.size ≤ N) →
    (∀ y ∈ parts, x.1 + x.2.size ≤ y.1 ∨ y.1 + y.2.size ≤ x.1) →
    parts.foldl Zig.writePart (Zig.writePart a x) = Zig.writePart (parts.foldl Zig.writePart a) x
  | [], _, _, _, _, _ => rfl
  | y :: ys, a, ha, hx, hy, hd => by
    have h1 := hy y List.mem_cons_self
    have h2 : Zig.writePart (Zig.writePart a x) y = Zig.writePart (Zig.writePart a y) x :=
      writeBytes_comm (by omega) (by omega) (hd y List.mem_cons_self)
    rw [List.foldl_cons, List.foldl_cons, h2]
    exact foldl_write_comm ys _ (by rw [Zig.writePart, Zig.writeBytes_size _ _ _ (by omega), ha]) hx
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) fun z hz => hd z (List.mem_cons_of_mem _ hz)

/-- Fields that fit and do not overlap have the same bytes in either order. -/
theorem fields_tupleEnc {size : Nat} (align : Nat) {τ : Type} (ps : Zig.Enc.Parts τ) (a : τ)
    (h : Zig.LayoutOk size (Zig.partSizes (ps.parts a)) = true) :
    Zig.Enc.fields size (ps.parts a) = (tupleEnc size align ps).encode a := by
  induction ps with
  | last => rfl
  | cons off e rest ih =>
    obtain ⟨h1, h2, h3⟩ := Zig.layoutOk_cons h
    show _ = Zig.writeBytes ((tupleEnc size align rest).encode a.2) off (e.encode a.1)
    rw [← ih a.2 h3, Zig.fields_eq, Zig.fields_eq]
    exact foldl_write_comm (x := (off, e.encode a.1)) _ _ (Array.size_replicate ..) h1
      (fun y hy => Zig.layoutOk_fit h3 (List.mem_map.2 ⟨y, hy, rfl⟩)) fun y hy => h2 _ (List.mem_map.2 ⟨y, hy, rfl⟩)

/-! ## The rule -/

variable {f : Func} {n : Nat} {t : TyId}

/-- `FieldsBy` of the encoding `enc` of the fields as one aggregate, for the dictionary `e` of a tuple of `size` bytes
that the generated code builds from the fields', whose values have the byte ranges `ranges`. -/
def TupleBy {τ : Type} (E : TyId → Option (Zig.Enc Value)) (f : Func) (n : Nat) (ts : List TyId) (offs : List Nat)
    (enc : τ → Value) (size align : Nat) (ranges : List (Nat × Nat)) (e : Zig.Enc τ) : Prop :=
  ∃ ps : Zig.Enc.Parts τ, tupleEnc size align ps = e ∧ ∃ items, (∀ a, enc a = .ofList (items a)) ∧
    FieldsBy E f n ts offs items ps ∧ ∀ a, fieldsOk f n ts (items a) = true → Zig.partSizes (ps.parts a) = ranges

section
variable {E : TyId → Option (Zig.Enc Value)}

theorem StoredBy.size_encode {α : Type} {enc : α → Value} {e : Zig.Enc α} (h : StoredBy E f n t enc e)
    (hz : ∀ d, E t = some d → Sized d) (a : α) (ha : valOkIn f n t (enc a) = true) : (e.encode a).size = e.size := by
  obtain ⟨d, hd, he⟩ := h
  rw [← he.encode a ha, ← he.size]
  exact hz d hd _

theorem TupleBy.last {α : Type} {o size align : Nat} {enc : α → Value} {e : Zig.Enc α}
    (hz : ∀ d, E t = some d → Sized d) (h : StoredBy E f n t enc e) :
    TupleBy E f n [t] [o] (Value.tupLast enc) size align [(o, e.size)] (Zig.Enc.tupleLast size align o e) := by
  refine ⟨.last o e, rfl, fun a => [enc a], fun _ => rfl, .last h, fun a ha => ?_⟩
  rw [fieldsOk_cons, Bool.and_eq_true] at ha
  show [(o, (e.encode a).size)] = [(o, e.size)]
  rw [h.size_encode hz a ha.1]

theorem TupleBy.cons {α β : Type} {ts : List TyId} {o size align : Nat} {offs : List Nat} {enc : α → Value}
    {encs : β → Value} {ranges : List (Nat × Nat)} {e : Zig.Enc α} {es : Zig.Enc β}
    (hz : ∀ d, E t = some d → Sized d) (h : StoredBy E f n t enc e)
    (hs : TupleBy E f n ts offs encs size align ranges es) :
    TupleBy E f n (t :: ts) (o :: offs) (Value.tupCons enc encs) size align ((o, e.size) :: ranges)
      (Zig.Enc.tupleCons o e es) := by
  obtain ⟨ps, rfl, items, he, hf, hp⟩ := hs
  refine ⟨.cons o e ps, rfl, fun p => enc p.1 :: items p.2, fun p => congrArg (Value.aggCons _) (he p.2), .cons h hf,
    fun a ha => ?_⟩
  rw [fieldsOk_cons, Bool.and_eq_true] at ha
  show (o, (e.encode a.1).size) :: Zig.partSizes (ps.parts a.2) = (o, e.size) :: ranges
  rw [h.size_encode hz a.1 ha.1, hp a.2 ha.2]

/-- **A tuple with fields** through the dictionaries that `E` gives these: the dictionary that the generated code builds
from them, which fit in its size and do not overlap. -/
theorem TupleBy.tuple {τ : Type} {fields : Array TyId} {l : Layout} {size align : Nat} {enc : τ → Value}
    {ranges : List (Nat × Nat)} {e : Zig.Enc τ} (h : f.types[t]? = some (.tuple fields)) (hly : f.layouts[t]? = some l)
    (hsz : l.size = some size) (hal : l.align = some align) (hof : (l.offsets.size == fields.size) = true)
    (hs : TupleBy E f n fields.toList l.offsets.toList enc size align ranges e)
    (hok : Zig.LayoutOk size ranges = true) :
    ∃ d, structEncOf f.layouts[t]? fields.size (fields.toList.mapM E) = some d ∧
      EncVia (valOkIn f (n + 1) t · = true) enc d e := by
  obtain ⟨ps, rfl, items, hi, ⟨ds, hds, henc, hdec⟩, hp⟩ := hs
  refine ⟨structEnc size align (l.offsets.toList.zip ds), ?_, (tupleEnc_size ..).symm, (tupleEnc_align ..).symm,
    fun a ha => ?_, fun bs => ?_⟩
  · simp only [hds, structEncOf, hly, hsz, hal, hof, ↓reduceIte]
  · rw [hi, valOkIn_tuple h] at ha
    rw [hi]
    show (match (Value.ofList _).items? with | some vs => Zig.Enc.fields _ _ | none => _) = _
    rw [Value.items?_ofList]
    exact (congrArg _ (henc _ ha)).trans (fields_tupleEnc align ps a (by rw [hp a ha]; exact hok))
  · show ((l.offsets.toList.zip ds).mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1) >>=
      (fun vs => pure (Value.ofList vs)) = enc <$> (tupleEnc size align ps).decode bs
    rw [hdec, tupleEnc_decode size align, bind_assoc, map_eq_pure_bind]
    simp only [pure_bind, hi]

end

/-- `TupleBy` in memory (`StoredFields`). -/
def TupleParts {τ : Type} (f : Func) (n : Nat) (ts : List TyId) (offs : List Nat) (enc : τ → Value) (size align : Nat)
    (ranges : List (Nat × Nat)) (e : Zig.Enc τ) : Prop := TupleBy (encOf f n) f n ts offs enc size align ranges e

theorem Stored.size_encode {α : Type} {enc : α → Value} {e : Zig.Enc α} (h : Stored f n t enc e)
    (hz : sizedTy f n t = true) (a : α) (ha : valOkIn f n t (enc a) = true) : (e.encode a).size = e.size :=
  StoredBy.size_encode h (fun _ => encOf_sized f n t hz) a ha

theorem TupleParts.last {α : Type} {o size align : Nat} {enc : α → Value} {e : Zig.Enc α} (hz : sizedTy f n t = true)
    (h : Stored f n t enc e) :
    TupleParts f n [t] [o] (Value.tupLast enc) size align [(o, e.size)] (Zig.Enc.tupleLast size align o e) :=
  TupleBy.last (fun _ => encOf_sized f n t hz) h

theorem TupleParts.cons {α β : Type} {ts : List TyId} {o size align : Nat} {offs : List Nat} {enc : α → Value}
    {encs : β → Value} {ranges : List (Nat × Nat)} {e : Zig.Enc α} {es : Zig.Enc β} (hz : sizedTy f n t = true)
    (h : Stored f n t enc e) (hs : TupleParts f n ts offs encs size align ranges es) :
    TupleParts f n (t :: ts) (o :: offs) (Value.tupCons enc encs) size align ((o, e.size) :: ranges)
      (Zig.Enc.tupleCons o e es) := TupleBy.cons (fun _ => encOf_sized f n t hz) h hs

/-- **A tuple with fields**: the dictionary that the generated code builds from its fields', which fit in its size and do
not overlap. -/
theorem Stored.tuple {τ : Type} {fields : Array TyId} {l : Layout} {size align : Nat} {enc : τ → Value}
    {ranges : List (Nat × Nat)} {e : Zig.Enc τ} (h : f.types[t]? = some (.tuple fields)) (hly : f.layouts[t]? = some l)
    (hsz : l.size = some size) (hal : l.align = some align) (hof : (l.offsets.size == fields.size) = true)
    (hs : TupleParts f n fields.toList l.offsets.toList enc size align ranges e)
    (hok : Zig.LayoutOk size ranges = true) : Stored f (n + 1) t enc e := by
  obtain ⟨d, hd, hv⟩ := TupleBy.tuple h hly hsz hal hof hs hok
  exact ⟨d, by simp only [encOf, h]; exact hd, hv⟩

end Air2Lean.Sem
