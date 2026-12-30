import Air2Lean.SemStruct
import ZigLean.EndianLemmas
import ZigLean.PackedExtLemmas
import ZigLean.VecStride
import ZigLean.Mem.WidthLemmas
import ZigLean.Conc.Lemmas
import ZigLean.Sep.Mem.ReadsBack

/-!
# The interpreter's memory dictionaries read back what they store (V01)

For each kind of dictionary of `Sem.encOf`, at every profile (pointer width, byte order, alignment caps,
padding rule): the bytes of a value have the dictionary's size and decode to the value (`RoundTrips`,
ZigLean's `Enc.ReadsBack` of one value). An aggregate's reads back when its parts' do, fit and do not
overlap, so the scalar facts give every nesting.

What does not read back, and why:

* a NaN: its bits are undefined in memory (`Float.detMask`), so a load of one is `.unspecified`
  (`floatEncAt_nan`);
* a packed value with undetermined bits (a packed union's undefined bytes, a NaN field): the bits read
  back, where they are determined (`packedEnc_det`: a dictionary all of whose bits are);
* a packed union with padding bits: a store writes the union's bits, not the padding of its bytes
  (`paddedUnionEnc`).
-/

namespace Air2Lean.Sem

open Zig

/-- The dictionary `d` reads the value `v` back from the bytes that it stores. -/
abbrev RoundTrips (d : Zig.Enc Value) (v : Value) : Prop := Zig.Enc.ReadsBack d.encode d v

/-! ## Scalars -/

theorem readsBack_of_lawful {α : Type} {e : Zig.Enc α} (h : @Zig.LawfulEnc α e) (a : α) :
    Zig.Enc.ReadsBack e.encode e a :=
  ⟨@Zig.LawfulEnc.size_encode α e h a, @Zig.LawfulEnc.decode_encode α e h a⟩

/-- A dictionary of values reads back what the dictionary it is built from does. -/
theorem RoundTrips.via {α : Type} {e : Zig.Enc α} {inj : α → Value} {proj : Value → Option α} {a : α}
    (hp : proj (inj a) = some a) (h : Zig.Enc.ReadsBack e.encode e a) :
    RoundTrips (encVia e inj proj) (inj a) := by
  have he : (encVia e inj proj).encode (inj a) = e.encode a := by
    show (match proj (inj a) with | some a => e.encode a | none => _) = _
    rw [hp]
  refine ⟨?_, ?_⟩
  · rw [he]; exact h.size_encode
  · rw [he]
    show inj <$> e.decode (e.encode a) = _
    rw [h.decode_encode, map_pure]

theorem intCap_valid (f : Func) (w : Nat) : capValid (intCap f w) = true := by
  unfold intCap Dialect.intAlignCap Dialect.alignCap8
  split
  · rfl
  · split <;> rfl

/-- `intCap` leaves out only a cap that changes nothing: the size and alignment of an integer are the ones
under the target's cap. -/
theorem intCap_eq (f : Func) (w : Nat) :
    Zig.intAlignAt (intCap f w) w = Zig.intAlignAt f.dialect.intAlignCap w ∧
      Zig.intSizeAt (intCap f w) w = Zig.intSizeAt f.dialect.intAlignCap w := by
  have h : Zig.intAlignAt (intCap f w) w = Zig.intAlignAt f.dialect.intAlignCap w := by
    unfold intCap
    split
    · next hw =>
      unfold Dialect.intAlignCap Dialect.alignCap8
      split
      · exact (Nat.min_eq_left hw).symm
      · rfl
    · rfl
  exact ⟨h, by rw [Zig.intSizeAt, Zig.intSizeAt, h]⟩

theorem intEncAt_lawful (f : Func) (w : Nat) (c : Option Nat) : @Zig.LawfulEnc (BitVec w) (intEncAt f w c) := by
  generalize he : intEncAt f w c = e
  unfold intEncAt at he
  split at he <;> subst he
  · exact Zig.lawfulEnc_bitVec w
  · exact Zig.intEncOf_lawful .big w
  · exact Zig.intEncOf_lawful _ w _

/-- An integer of every width, at every profile. -/
theorem intEnc_lawful {f : Func} {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)} (h : intEnc f s w = some e) :
    @Zig.LawfulEnc (BitVec w) e := by
  unfold intEnc at h
  rw [withIntCap_eq] at h
  split at h
  · cases h; exact intEncAt_lawful f w _
  · split at h <;> cases h
    · exact Zig.intEncExt_lawful _ s w _ (intCap_valid f w)
    · exact intEncAt_lawful f w _

theorem boolEnc_lawful (f : Func) : @Zig.LawfulEnc Bool (boolEnc f) := by
  generalize he : boolEnc f = e
  unfold boolEnc withBoolEnc at he
  split at he <;> subst he
  · exact inferInstanceAs (Zig.LawfulEnc Bool)
  · exact Zig.boolEncLoose_lawful

/-- A float that is no NaN, at every byte order, alignment cap and word split. -/
theorem floatEncAt_readsBack (f : Func) (t : TyId) (fmt : FloatFmt) {x : Zig.Float fmt} (h : x.isNaN = false) :
    Zig.Enc.ReadsBack (floatEncAt f t fmt).encode (floatEncAt f t fmt) x :=
  ⟨Zig.floatEncOf_size_encode_words _ fmt x _ _, Zig.floatEncOf_decode_encode_words _ fmt h _ _⟩

/-- A NaN does not read back: its bits are undefined in memory. -/
theorem floatEncAt_nan (f : Func) (t : TyId) (fmt : FloatFmt) {x : Zig.Float fmt} (h : x.isNaN = true) :
    (floatEncAt f t fmt).decode ((floatEncAt f t fmt).encode x) = throw .unspecified :=
  Zig.floatEncOf_decode_encode_nan_words _ fmt h _ _

theorem floatEnc_roundTrips {f : Func} {t : TyId} {fmt : FloatFmt} {e : Zig.Enc Value} (he : floatEnc f t fmt = some e)
    {x : Zig.Float fmt} (h : x.isNaN = false) : RoundTrips e (.float fmt x) := by
  unfold floatEnc at he
  dsimp only at he
  split at he <;> cases he
  exact .via (by simp [floatLane]) (floatEncAt_readsBack f t fmt h)

/-! ## Model handles -/

/-- A `std.Thread` at either pointer width. -/
theorem threadEnc_roundTrips {f : Func} {n : Nat} {t : TyId} {e : Zig.Enc Value} (ht : f.types[t]? = some .thread)
    (he : encOf f (n + 1) t = some e) (tid : Zig.ThreadId) : RoundTrips e (.handle (.thread tid)) := by
  simp only [encOf, ht] at he
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 he
  exact .via rfl (readsBack_of_lawful (Zig.threadEnc_lawful w) tid)

/-- A `std.Io`. -/
theorem ioEnc_roundTrips {f : Func} {n : Nat} {t : TyId} {e : Zig.Enc Value} (ht : f.types[t]? = some .io)
    (he : encOf f (n + 1) t = some e) : RoundTrips e (.handle .io) := by
  simp only [encOf, ht] at he
  split at he <;> cases he
  exact .via rfl (readsBack_of_lawful (inferInstance : Zig.LawfulEnc Zig.Io) ⟨⟩)

/-- An `Io.Group` without tasks. -/
theorem ioGroupEnc_roundTrips {f : Func} {n : Nat} {t : TyId} {e : Zig.Enc Value} (ht : f.types[t]? = some .ioGroup)
    (he : encOf f (n + 1) t = some e) : RoundTrips e (.handle .ioGroup) := by
  simp only [encOf, ht] at he
  split at he <;> cases he
  exact .via rfl (readsBack_of_lawful (inferInstance : Zig.LawfulEnc Zig.IoGroup) ⟨⟩)

/-! ## Pointers and slices -/

theorem ptrEnc_lawful (w : PtrWidth) : @Zig.LawfulEnc Zig.Ptr (Zig.ptrEnc w) :=
  @Zig.LawfulEnc.mk _ (Zig.ptrEnc w) (Zig.ptrEnc_size_encode w) (Zig.ptrEnc_roundtrip w)

/-- A plain pointer at either pointer width. -/
theorem ptrValEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : ptrValEnc f = some e) (p : Zig.Ptr) :
    RoundTrips e (.ptr p) := by
  obtain ⟨w, rfl⟩ := ptrValEnc_some he
  exact .via rfl (readsBack_of_lawful (ptrEnc_lawful w) p)

/-- A nullable pointer, address zero too. -/
theorem nullPtrEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : nullPtrEnc f = some e) (p : Zig.Ptr) :
    RoundTrips e (.ptr p) := by
  obtain ⟨w, rfl⟩ := nullPtrEnc_some he
  exact .via rfl (readsBack_of_lawful (Zig.nullablePtrEncOf_lawful w) p)

theorem ptrBytes_of_w32 {f : Func} (h : ptrWidth? f = some .w32) : f.dialect.ptrBytes = 4 := by
  unfold ptrWidth? at h
  split at h <;> first | assumption | cases h

/-- A slice whose length is a `usize` of the target (`sliceFits`), through the dictionaries `e64` and `e32`
of either pointer width. -/
theorem sliceEncBy_roundTrips {f : Func} {e64 : ByteOrder → Zig.Enc Zig.Slice} {e32 : Zig.Enc Zig.Slice32}
    (h64 : ∀ o, @Zig.LawfulEnc _ (e64 o)) (h32 : @Zig.LawfulEnc _ e32) {e : Zig.Enc Value}
    (he : sliceEncBy f e64 e32 = some e) {s : Zig.Slice} (hs : sliceFits f (.slice s) = true) :
    RoundTrips e (.slice s) := by
  unfold sliceEncBy at he
  split at he <;> cases he
  · exact .via rfl (readsBack_of_lawful (h64 _) s)
  · next hw _ =>
    have h4 := ptrBytes_of_w32 hw
    obtain ⟨s', hn, rfl⟩ := narrowSlice_wide (s := s) (by simpa [sliceFits, h4] using hs)
    exact .via (inj := fun s => .slice (wideSlice s)) hn (readsBack_of_lawful h32 s')

theorem sliceValEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : sliceValEnc f = some e) {s : Zig.Slice}
    (hs : sliceFits f (.slice s) = true) : RoundTrips e (.slice s) :=
  sliceEncBy_roundTrips (e64 := Zig.sliceEncOf) Zig.sliceEncOf_lawful (inferInstanceAs (Zig.LawfulEnc Zig.Slice32)) he hs

theorem nullSliceEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : nullSliceEnc f = some e) {s : Zig.Slice}
    (hs : sliceFits f (.slice s) = true) : RoundTrips e (.slice s) :=
  sliceEncBy_roundTrips (e64 := Zig.nullableSliceEncAt) Zig.nullableSliceEncAt_lawful
    (Zig.nullableSliceEncOf_lawful .w32) he hs

/-- An optional plain pointer: `null` and every pointer. -/
theorem optPtrEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : optPtrEnc f = some e) (o : Option Zig.Ptr) :
    RoundTrips e (Value.ofOpt .ptr o) := by
  obtain ⟨w, rfl⟩ := optPtrEnc_some he
  refine .via (by cases o <;> rfl) ⟨?_, Zig.optPtrEnc_roundtrip w o⟩
  cases o with
  | none => exact Array.size_replicate ..
  | some p => exact Zig.ptrFrags_size w p

/-- An optional plain slice: `null`, and a slice whose length is a `usize` of the target. -/
theorem optSliceEnc_roundTrips {f : Func} {e : Zig.Enc Value} (he : optSliceEnc f = some e) {o : Option Zig.Slice}
    (hs : ∀ s, o = some s → sliceFits f (.slice s) = true) : RoundTrips e (Value.ofOpt .slice o) := by
  unfold optSliceEnc at he
  split at he <;> cases he
  · exact .via (by cases o <;> rfl) (readsBack_of_lawful (Zig.optSliceEncOf_lawful _) o)
  · next hw _ =>
    have h4 := ptrBytes_of_w32 hw
    cases o with
    | none =>
      exact .via (inj := Value.ofOpt fun s => .slice (wideSlice s)) (a := (none : Option Zig.Slice32)) rfl
        (readsBack_of_lawful (Zig.optSliceEnc_lawful .w32) none)
    | some s =>
      obtain ⟨s', hn, rfl⟩ := narrowSlice_wide (s := s) (by simpa [sliceFits, h4] using hs s rfl)
      exact .via (inj := Value.ofOpt fun s => .slice (wideSlice s)) (a := some s')
        (by simp only [Value.ofOpt, optProj, sliceOf?, Option.bind_some, hn, Option.map_some])
        (readsBack_of_lawful (Zig.optSliceEnc_lawful .w32) (some s'))

/-! ## Enums and errors -/

/-- An enum: a tag that names a value, or any tag of an open enum. -/
theorem enumEnc_roundTrips {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)} (he : @Zig.LawfulEnc _ e) {ex : Bool}
    {fields : Array (String × Int)} {x : BitVec w} (h : (!ex || (Value.int s w x).named fields) = true) :
    RoundTrips (enumEnc s w e ex fields) (.int s w x) := by
  have hx : (enumEnc s w e ex fields).encode (.int s w x) = e.encode x := by
    show (if h : w = w then e.encode (x.cast h) else _) = _
    rw [dif_pos rfl]; rfl
  refine ⟨?_, ?_⟩
  · rw [hx]; exact @Zig.LawfulEnc.size_encode _ e he x
  · rw [hx]
    show (e.decode (e.encode x) >>= fun x =>
      if !ex || (Value.int s w x).named fields then pure (Value.int s w x) else throw .illegal) = _
    rw [@Zig.LawfulEnc.decode_encode _ e he x, pure_bind, if_pos h]

/-- An error of the declared set, at every error width. -/
theorem errSetEnc_roundTrips {b : Nat} (hb : ValidErrBits b) {d : ErrorDomain} {n : ErrName}
    (hn : d.names.contains n = true) : RoundTrips (errSetEnc b d) (.errName n) := by
  unfold errSetEnc
  exact .via rfl ⟨Zig.errorEncW_size_encode b d n, Zig.errorEncW_roundtrip hb d n hn⟩

/-- An optional error: `null`, and an error of the declared set. -/
theorem optErrEnc_roundTrips {b : Nat} (hb : ValidErrBits b) {d : ErrorDomain} {o : Option ErrName}
    (hn : ∀ n, o = some n → d.names.contains n = true) : RoundTrips (optErrEnc b d) (Value.ofOpt .errName o) := by
  have h : Zig.Enc.ReadsBack (Zig.optionalErrorEncW b d).encode (Zig.optionalErrorEncW b d) o :=
    ⟨Zig.optionalErrorEncW_size_encode b d o, Zig.optionalErrorEncW_roundtrip hb d o hn⟩
  unfold optErrEnc
  cases o with
  | none => exact .via (a := none) rfl h
  | some n => exact .via (a := some n) rfl h

/-- An error union over a payload that reads back, at every error width: a payload, or an error of the
declared set. -/
theorem errUnionEnc_ok {b : Nat} (hb : ValidErrBits b) (d : Option ErrorDomain) {e : Zig.Enc Value} {v : Value}
    (h : RoundTrips e v) : RoundTrips (errUnionEnc b d e) (.errOk v) := by
  unfold errUnionEnc
  refine .via (a := (Except.ok v : Except ErrName Value)) rfl ?_
  cases d with
  | none => exact .errorUnion_ok hb rfl rfl h
  | some d => exact .errorUnion_ok hb rfl rfl h

theorem errUnionEnc_err {b : Nat} (hb : ValidErrBits b) (d : Option ErrorDomain) (e : Zig.Enc Value) {n : ErrName}
    (hn : d.all (·.names.contains n) = true) : RoundTrips (errUnionEnc b d e) (.errErr n) := by
  unfold errUnionEnc
  refine .via (a := (Except.error n : Except ErrName Value)) rfl ?_
  cases d with
  | none => exact .errorUnion_error hb rfl rfl rfl rfl
  | some d => exact .errorUnion_error hb rfl rfl hn hn

/-! ## Aggregates -/

/-- An array whose items read back. -/
theorem arrayEnc_roundTrips {n : Nat} {e : Zig.Enc Value} {v : Value} {vs : List Value} (hi : v.items? = some vs)
    (hn : vs.length = n) (h : ∀ x ∈ vs, RoundTrips e x) : RoundTrips (arrayEnc n e) v := by
  subst hn
  obtain rfl := ofList_of_items? hi
  letI := e
  let xs : Vector Value vs.length := ⟨vs.toArray, by simp⟩
  have hv : Value.ofList vs = (fun v : Vector Value vs.length => Value.ofList v.toList) xs := by simp [xs]
  have hm : ∀ x ∈ xs.toArray, x ∈ vs := fun x hx => by simpa [xs] using hx
  rw [hv]
  refine .via ?_ ⟨?_, ?_⟩
  · simp [Value.items?_ofList, xs]
  · exact Zig.vector_size_encode_of xs fun x hx => (h x (hm x hx)).size_encode
  · exact Zig.vector_decode_encode_of xs (fun x hx => (h x (hm x hx)).size_encode)
      fun x hx => (h x (hm x hx)).decode_encode

/-- An optional whose payload reads back, also from a longer string (`PrefixDecode`: the payload is read from
the bytes of the whole optional). -/
theorem optEnc_some {e : Zig.Enc Value} (hp : @PrefixDecode Value e) {v : Value} (h : RoundTrips e v) :
    RoundTrips (optEnc e) (.optSome v) := by
  unfold optEnc
  exact .via (a := some v) rfl (.option_some (D := Zig.Enc.optionWith e) (D' := Zig.Enc.optionWith e) rfl rfl h)

theorem optEnc_none (e : Zig.Enc Value) : RoundTrips (optEnc e) .optNone := by
  unfold optEnc
  exact .via (a := none) rfl (.option_none (D := Zig.Enc.optionWith e) (D' := Zig.Enc.optionWith e) rfl rfl)

/-- The byte ranges of a struct's fields. -/
def partRanges (parts : List (Nat × Zig.Enc Value)) : List (Nat × Nat) := parts.map fun p => (p.1, p.2.size)

/-- The bytes of the fields `vs`, each at its offset. -/
def encodedParts (parts : List (Nat × Zig.Enc Value)) (vs : List Value) : List (Nat × Array Zig.Byte) :=
  (parts.zip vs).map fun (part, w) => (part.1, part.2.encode w)

theorem partSizes_encodedParts : ∀ {parts : List (Nat × Zig.Enc Value)} {vs : List Value}, parts.length = vs.length →
    (∀ x ∈ parts.zip vs, RoundTrips x.1.2 x.2) → Zig.partSizes (encodedParts parts vs) = partRanges parts
  | [], _, _, _ => rfl
  | p :: ps, [], hl, _ => by cases hl
  | p :: ps, v :: vs, hl, h => by
    have ih := partSizes_encodedParts (parts := ps) (vs := vs) (Nat.succ.inj hl) fun x hx => h x (by simp [hx])
    have hv := (h (p, v) (by simp)).size_encode
    simp only [encodedParts, partRanges, Zig.partSizes, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [hv, ih]

/-- The fields after any parts `pre` read back from the whole struct's bytes. -/
theorem mapM_decodeAt {size : Nat} : ∀ {parts : List (Nat × Zig.Enc Value)} {vs : List Value}
    (pre : List (Nat × Array Zig.Byte)), parts.length = vs.length → (∀ x ∈ parts.zip vs, RoundTrips x.1.2 x.2) →
    LayoutOk size (Zig.partSizes (pre ++ encodedParts parts vs)) = true →
    (parts.mapM fun part =>
      @Zig.Enc.decodeAt Value part.2 (Zig.Enc.fields size (pre ++ encodedParts parts vs)) part.1) = pure vs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, hl, _, _ => by cases hl
  | _ :: _, [], _, hl, _, _ => by cases hl
  | p :: ps, v :: vs, pre, hl, h, hok => by
    have hv := h (p, v) (by simp)
    have e : pre ++ encodedParts (p :: ps) (v :: vs) =
        (pre ++ [(p.1, p.2.encode v)]) ++ encodedParts ps vs := by simp [encodedParts]
    have hd : @Zig.Enc.decodeAt Value p.2 (Zig.Enc.fields size (pre ++ encodedParts (p :: ps) (v :: vs))) p.1 =
        pure v := by
      show p.2.decode (Array.extract _ p.1 (p.1 + p.2.size)) = _
      have hx := Zig.fields_extract (N := size) (o := p.1) (cs := p.2.encode v) (pre := pre)
        (post := encodedParts ps vs) (by simpa [encodedParts] using hok)
      have hx' : (Zig.Enc.fields size (pre ++ encodedParts (p :: ps) (v :: vs))).extract p.1
          (p.1 + p.2.size) = p.2.encode v := by
        rw [← hv.size_encode]; simpa [encodedParts] using hx
      rw [hx', hv.decode_encode]
    rw [List.mapM_cons, hd, pure_bind, e,
      mapM_decodeAt (pre ++ [(p.1, p.2.encode v)]) (Nat.succ.inj hl) (fun x hx => h x (by simp [hx])) (e ▸ hok)]
    rfl

/-- **A struct or tuple** whose fields read back, fit in its size and do not overlap. -/
theorem structEnc_roundTrips {size align : Nat} {parts : List (Nat × Zig.Enc Value)} {v : Value} {vs : List Value}
    (hi : v.items? = some vs) (hl : parts.length = vs.length) (h : ∀ x ∈ parts.zip vs, RoundTrips x.1.2 x.2)
    (hok : LayoutOk size (partRanges parts) = true) : RoundTrips (structEnc size align parts) v := by
  have hok' : LayoutOk size (Zig.partSizes ([] ++ encodedParts parts vs)) = true := by
    rw [List.nil_append, partSizes_encodedParts hl h]; exact hok
  have he : (structEnc size align parts).encode v = Zig.Enc.fields size (encodedParts parts vs) := by
    show (match v.items? with | some vs => Zig.Enc.fields size _ | none => _) = _
    rw [hi]; rfl
  refine ⟨?_, ?_⟩
  · rw [he]; exact Zig.fields_size hok'
  · rw [he]
    show ((parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 (Zig.Enc.fields size (encodedParts parts vs))
      part.1) >>= fun vs => pure (Value.ofList vs)) = _
    rw [show encodedParts parts vs = [] ++ encodedParts parts vs from rfl, mapM_decodeAt [] hl h hok', pure_bind,
      ← ofList_of_items? hi]

/-- **A tagged union** whose tag and whose payload, by the dictionary of the field that the tag selects, read
back, fit and do not overlap. -/
theorem unionEnc_roundTrips {size align to po : Nat} {te e : Zig.Enc Value} {parts : List (Value × Zig.Enc Value)}
    {v tag x tv : Value} (hi : v.items? = some [tag, x]) (hf : parts.find? (·.1 == tag) = some (tv, e))
    (ht : RoundTrips te tag) (hx : RoundTrips e x)
    (hok : LayoutOk size [(to, te.size), (po, e.size)] = true) :
    RoundTrips (unionEnc size align to po te parts) v := by
  have hs : RoundTrips (structEnc size align [(to, te), (po, e)]) v :=
    structEnc_roundTrips hi rfl (by simp [ht, hx]) hok
  have he : (unionEnc size align to po te parts).encode v = (structEnc size align [(to, te), (po, e)]).encode v := by
    show (match v.items? with | some [tag, _] => _ | _ => _) = _
    rw [hi]
    show (match parts.find? (·.1 == tag) with | some (_, e) => _ | none => _) = _
    rw [hf]
  refine ⟨?_, ?_⟩
  · rw [he]; exact hs.size_encode
  · rw [he]
    have hm := mapM_decodeAt (size := size) (parts := [(to, te), (po, e)]) (vs := [tag, x]) [] rfl
      (by simp [ht, hx]) (by rw [List.nil_append, partSizes_encodedParts rfl (by simp [ht, hx])]; exact hok)
    have hb : (structEnc size align [(to, te), (po, e)]).encode v =
        Zig.Enc.fields size ([] ++ encodedParts [(to, te), (po, e)] [tag, x]) := by
      show (match v.items? with | some vs => Zig.Enc.fields size _ | none => _) = _
      rw [hi]; rfl
    rw [hb]
    generalize Zig.Enc.fields size ([] ++ encodedParts [(to, te), (po, e)] [tag, x]) = bs at hm ⊢
    simp only [List.mapM_cons, List.mapM_nil] at hm
    show (@Zig.Enc.decodeAt Value te bs to >>= fun tag => match parts.find? (·.1 == tag) with
      | some (_, e) => (do pure (Value.ofList [tag, ← @Zig.Enc.decodeAt Value e bs po]) : Zig.Result Value)
      | none => throw .illegal) = _
    obtain ⟨t', h1, hm⟩ := Result.bind_ok (congrArg ExceptT.run hm)
    obtain ⟨xs, h2, hm⟩ := Result.bind_ok hm
    obtain ⟨x', h3, h2⟩ := Result.bind_ok h2
    cases h2
    cases hm
    rw [show @Zig.Enc.decodeAt Value te bs to = pure tag from h1, pure_bind, hf]
    show (@Zig.Enc.decodeAt Value e bs po >>= fun x => pure (Value.ofList [tag, x])) = _
    rw [show @Zig.Enc.decodeAt Value e bs po = pure x from h3, pure_bind, ← ofList_of_items? hi]

/-- An `extern` union, or a packed one without padding bits: its bytes, whatever they are. -/
theorem rawEnc_roundTrips {size align : Nat} {bs : Array Zig.Byte} (h : bs.size = size) :
    RoundTrips (rawEnc size align) (.bytes bs) := by
  subst h
  have hr : ∀ cs : Array Zig.Byte, (Zig.Raw.ofArray cs.size cs).toArray = cs := fun cs => by
    apply Array.ext
    · simp [Zig.Raw.ofArray]
    · intro i h1 h2
      simp [Zig.Raw.ofArray, h2]
  refine ⟨congrArg Array.size (hr bs), ?_⟩
  show (pure (.bytes (Zig.Raw.ofArray bs.size (Zig.Raw.ofArray bs.size bs).toArray).toArray) : Zig.Result Value) = _
  rw [hr bs, hr bs]

/-! ## Packed types -/

theorem backingEnc_lawful (s : PackedStore) (w : Nat) : @Zig.LawfulEnc (BitVec w) (backingEnc s w) := by
  generalize he : backingEnc s w = e
  unfold backingEnc at he
  split at he <;> subst he
  · exact Zig.backingEncExt_lawful _ _ _
  · exact Zig.intEncOf_lawful _ _ _

/-- **A packed struct** all of whose bits are determined: the bits read back, at every byte order, cap and
padding place, and make the value again if they are one (`Zig.Packed.ofBits?`). -/
theorem packedEnc_det (s : PackedStore) {d : PackedDict} (hd : d.det = true) (v : Value) :
    ((packedEnc s d).encode v).size = (packedEnc s d).size ∧
      (packedEnc s d).decode ((packedEnc s d).encode v) =
        @Zig.Packed.ofBits? Value d.bits d.inst (@Zig.Packed.toBits Value d.bits d.inst v) := by
  have he : (packedEnc s d).encode v = (backingEnc s d.bits).encode (@Zig.Packed.toBits Value d.bits d.inst v) := by
    show (if d.det then _ else _) = _
    rw [if_pos hd]
  have hl := readsBack_of_lawful (backingEnc_lawful s d.bits) (@Zig.Packed.toBits Value d.bits d.inst v)
  refine ⟨by rw [he]; exact hl.size_encode, ?_⟩
  rw [he]
  show ((backingEnc s d.bits).decode _ >>= _) = _
  rw [hl.decode_encode, pure_bind]

/-! ## Vectors -/

/-- A vector, through a lawful dictionary of its lanes' Lean type. -/
theorem vecEnc_roundTrips {α : Type} {n : Nat} {e : Zig.Enc (Zig.Vec α n)} (he : @Zig.LawfulEnc _ e) {inj : α → Value}
    {proj : Value → Option α} (hp : ∀ a, proj (inj a) = some a) (x : Zig.Vec α n) :
    RoundTrips (vecEnc n e inj proj) (.ofList (x.lanes.toList.map inj)) := by
  unfold vecEnc
  refine .via (inj := fun v : Zig.Vec α n => Value.ofList (v.lanes.toList.map inj)) (a := x) ?_
    (readsBack_of_lawful he x)
  have hm : ∀ l : List α, (l.map inj).mapM proj = some l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, hp, ih]
  obtain ⟨⟨⟨l⟩, hl⟩⟩ := x
  simpa [Value.items?_ofList, hm] using hl

end Air2Lean.Sem
