import Air2Lean.SemStored
import Air2Lean.SemArray

/-!
# Values carried as bytes, in certificates

A value with undefined parts is its bytes, in the interpreter (`Value.bytes`, `Air2Lean/Sem.lean` §Values carried as
bytes) as in the generated code (`Zig.Bytes`), so a certificate states equality of the two. The rules are for every
type that is carried:

* `Typed.carried`: the values of a carried type are the arrays of bytes, of any length;
* `loadEnc_carried`: a load copies as the generated `Zig.loadCopy` does. The copy is the same function (`copyOf_*`,
  one rule for each kind of type): the interpreter's is made with ZigLean's functions too, and a leaf copies through
  the interpreter's dictionary as through the generated one (`Stored`);
* `storeEnc_carried`: a store writes the bytes;
* `carriedPart_*`: a read of a part gives its bytes or the value decoded from them (`partVal_*`), as `Zig.Bytes.part`,
  `item`, `option`, `errUnion` and `get` do.
-/

namespace Air2Lean.Sem

open Zig

/-- The bytes of a carried value. -/
def Value.toBytes : Value → Array Zig.Byte
  | .bytes bs => bs
  | _ => #[]

/-- Not by `rfl` alone: `simp` puts no proof term for such a rewrite into a side condition (`typed_<f>_ok`), whose own
type it then does not match. -/
theorem Value.toBytes_bytes (bs : Array Zig.Byte) : (Value.bytes bs).toBytes = bs := by cases bs; rfl

variable {f : Func} {n : Nat} {t : TyId}

theorem carriedTy?_none (h : (carriedTy? f t).isSome = true) : f.types[t]? = none := by
  unfold carriedTy? at h
  split at h
  · next hb => exact Array.getElem?_eq_none (Nat.le_of_lt (Bool.and_eq_true_iff.1 hb |>.1 |> of_decide_eq_true))
  · cases h

/-- The values of a carried type are the arrays of bytes. -/
theorem Typed.carried (h : (carriedTy? f t).isSome = true) : Typed f (n + 1) t Value.bytes Value.toBytes where
  ok_of {v} hv := by
    rw [← hv]
    simp only [valOkIn, carriedTy?_none h, h]
  inv v hv := by
    simp only [valOkIn, carriedTy?_none h] at hv
    cases v <;> first | rfl | cases hv

/-! ## Memory -/

/-- `Zig.loadCopy`, whose type argument says nothing. -/
def copyAt (size align : Nat) (p : Zig.Ptr) (c : Zig.Bytes.Copy) : MemM (Array Zig.Byte) :=
  Zig.loadCopy Unit size align p c

theorem loadCopy_copyAt (α : Type) (size align : Nat) (p : Zig.Ptr) (c : Zig.Bytes.Copy) :
    Zig.loadCopy α size align p c = copyAt size align p c := rfl

/-- A load of a carried value: the generated copy. -/
theorem loadEnc_carried {u : TyId} {size : Nat} {c : Zig.Bytes.Copy} (he : encFor f t = none)
    (hu : carriedTy? f t = some u) (hc : carriable f u = true) (hs : byteSize f u = size)
    (hcp : copyOf f.noBody (f.types.size + 1) u = c) (p : Zig.Ptr) (al : Nat) :
    loadEnc f t p al = Value.bytes <$> copyAt size al p c := by
  subst hs hcp
  simp only [loadEnc, he, loadCarried, hu, Option.filter_some, hc, ↓reduceIte, map_eq_pure_bind]
  rfl

/-- A store of a carried value: its bytes. -/
theorem storeEnc_carried (he : encFor f t = none) (hu : (carriedTy? f t).isSome = true) (p : Zig.Ptr) (al : Nat)
    (bs : Array Zig.Byte) : storeEnc f (some t) p al (.bytes bs) = Zig.storeBytes p al bs := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hu
  simp only [storeEnc, he, storeCarried, hu]

/-! ### The copy of each kind of type -/

/-- The parts of the types `ts` at the offsets `offs`, copied as `parts`. -/
def CopiedFields (f : Func) (n : Nat) (offs : List Nat) (ts : List TyId) (parts : List (Nat × Nat × Zig.Bytes.Copy)) :
    Prop :=
  ((offs.zip ts).map fun (off, c) => (off, byteSize f c, copyOf f n c)) = parts

theorem CopiedFields.nil : CopiedFields f n [] [] [] := rfl

theorem CopiedFields.cons {c : TyId} {o size : Nat} {offs : List Nat} {ts : List TyId} {k : Zig.Bytes.Copy}
    {parts : List (Nat × Nat × Zig.Bytes.Copy)} (hs : byteSize f c = size) (hk : copyOf f n c = k)
    (h : CopiedFields f n offs ts parts) : CopiedFields f n (o :: offs) (c :: ts) ((o, size, k) :: parts) := by
  subst hs hk h; rfl

theorem copyOf_some (he : (itemEnc? f t).isSome = true) : ∃ e, itemEnc? f t = some e := Option.isSome_iff_exists.1 he

theorem copyOf_struct {name layout : String} {fs : Array (String × TyId)} {offs : List Nat} {size : Nat}
    {parts : List (Nat × Nat × Zig.Bytes.Copy)} (h : f.types[t]? = some (.struct name layout fs))
    (hl : (layout == "packed") = false) (he : (itemEnc? f t).isSome = true)
    (ho : ((f.layouts[t]?).getD {}).offsets.toList = offs) (hs : byteSize f t = size)
    (hp : CopiedFields f n offs (fs.toList.map (·.2)) parts) :
    copyOf f (n + 1) t = Zig.Bytes.Copy.fields size parts := by
  obtain ⟨e, he⟩ := copyOf_some he
  subst ho hs hp
  simp only [copyOf, he, h, hl, Bool.false_eq_true, ↓reduceIte]

theorem copyOf_tuple {fs : Array TyId} {offs : List Nat} {size : Nat} {parts : List (Nat × Nat × Zig.Bytes.Copy)}
    (h : f.types[t]? = some (.tuple fs)) (he : (itemEnc? f t).isSome = true)
    (ho : ((f.layouts[t]?).getD {}).offsets.toList = offs) (hs : byteSize f t = size)
    (hp : CopiedFields f n offs fs.toList parts) : copyOf f (n + 1) t = Zig.Bytes.Copy.fields size parts := by
  obtain ⟨e, he⟩ := copyOf_some he
  subst ho hs hp
  simp only [copyOf, he, h]

theorem copyOf_array {len k size : Nat} {c : TyId} {s : Bool} {cp : Zig.Bytes.Copy}
    (h : f.types[t]? = some (.array len c s)) (he : (itemEnc? f t).isSome = true)
    (hk : len + (if s then 1 else 0) = k) (hs : byteSize f c = size) (hc : copyOf f n c = cp) :
    copyOf f (n + 1) t = Zig.Bytes.Copy.items k size cp := by
  obtain ⟨e, he⟩ := copyOf_some he
  subst hk hs hc
  simp only [copyOf, he, h]

theorem copyOf_option {c : TyId} {size sizeC : Nat} {cp : Zig.Bytes.Copy} (h : f.types[t]? = some (.optional c))
    (hl : (ptrOpt f t || (f.types[c]? matches some (.errorSet _))) = false) (he : (itemEnc? f t).isSome = true)
    (hs : byteSize f t = size) (hsc : byteSize f c = sizeC) (hc : copyOf f n c = cp) :
    copyOf f (n + 1) t = Zig.Bytes.Copy.option size sizeC cp := by
  obtain ⟨e, he⟩ := copyOf_some he
  subst hs hsc hc
  simp only [copyOf, he, h]
  exact ite_eq_right fun h => Bool.false_ne_true (hl.symm.trans h)

theorem copyOf_errUnion {s c : TyId} {size sizeC align b : Nat} {d : Option Zig.ErrorDomain} {cp : Zig.Bytes.Copy}
    (h : f.types[t]? = some (.errorUnion s c)) (he : (itemEnc? f t).isSome = true) (hd : errCodes? f s = some (b, d))
    (hl : layoutOf f c = some (sizeC, align)) (hs : byteSize f t = size) (hc : copyOf f n c = cp) :
    copyOf f (n + 1) t = Zig.Bytes.Copy.errUnion b d size sizeC align cp := by
  obtain ⟨e, he⟩ := copyOf_some he
  subst hs hc
  simp only [copyOf, he, h, hd, hl]

/-- Is a value of the type `t` copied as one value? -/
def leafTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]? with
  | some (.struct _ layout _) => layout == "packed"
  | some (.tuple _) | some (.array ..) | some (.errorUnion ..) | some (.union _ _ (some _) _) => false
  | some (.optional c) => ptrOpt f t || (f.types[c]? matches some (.errorSet _))
  | _ => true

theorem copyOf_leafTy {d : Zig.Enc Value} (hl : leafTy f t = true) (he : itemEnc? f t = some d) :
    copyOf f (n + 1) t = @Zig.Bytes.Copy.leaf Value d := by
  unfold leafTy at hl
  simp only [copyOf, he]
  split at hl
  any_goals cases hl
  · next h => simp only [h]; exact ite_eq_left hl
  · next h => simp only [h]; exact ite_eq_left hl
  · split <;> first | rfl | (exfalso; solve_by_elim)

/-- What a decode of loaded bytes gives, a decode of bytes gives. -/
theorem decodeLoad_range {α : Type} [Zig.Enc α] {blocks : Array Zig.Block} {bs : Array Zig.Byte} {a : α}
    (h : (Zig.decodeLoad blocks bs : Zig.Result α).run = some (.ok a)) :
    ∃ bs', (Zig.Enc.decode bs' : Zig.Result α).run = some (.ok a) := by
  unfold Zig.decodeLoad at h
  rw [ExceptT.run_mk] at h
  split at h
  · split at h
    · exact ⟨_, h⟩
    · cases h
  · exact ⟨_, h⟩

/-- A copy as one value through the interpreter's dictionary is one through the generated dictionary. `hr`: what the
generated one decodes is a value of the type. -/
theorem EncVia.leaf {α : Type} {ok : Value → Prop} {enc : α → Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc d e) (hr : ∀ bs a, (e.decode bs).run = some (.ok a) → ok (enc a)) :
    @Zig.Bytes.Copy.leaf Value d = @Zig.Bytes.Copy.leaf α e := by
  funext blocks bs
  have hx : (d.encode <$> @Zig.decodeLoad Value d blocks bs : Zig.Result _) =
      e.encode <$> @Zig.decodeLoad α e blocks bs := by
    rw [decodeLoad_via h, Functor.map_map]
    apply ExceptT.ext
    rw [ExceptT.run_map, ExceptT.run_map]
    cases hx : (@Zig.decodeLoad α e blocks bs).run with
    | none => rfl
    | some x => cases x with
      | error _ => rfl
      | ok a =>
        obtain ⟨bs', hb⟩ := @decodeLoad_range α e _ _ _ hx
        exact congrArg (some <| Except.ok ·) (h.encode a (hr _ _ hb))
  unfold Zig.Bytes.Copy.leaf
  rw [hx, h.size]

/-- The copy of a type that is copied as one value: `Stored` and `Typed` name its generated dictionary. -/
theorem copyOf_leaf {α : Type} {enc : α → Value} {dec : Value → α} {e : Zig.Enc α} (hl : leafTy f t = true)
    (hd : hasDicts f = true) (hs : Stored f.noBody (f.types.size + 1) t enc e)
    (ht : Typed f (f.types.size + 1) t enc dec) (hi : ∀ a, dec (enc a) = a) :
    copyOf f (n + 1) t = @Zig.Bytes.Copy.leaf α e := by
  obtain ⟨d, hs, h⟩ := hs
  have he : itemEnc? f t = some d := by simp only [itemEnc?, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
  rw [copyOf_leafTy hl he]
  exact h.leaf fun _ a _ => by rw [valOkIn_noBody]; exact ht.ok_of (congrArg enc (hi a))

/-! ## Reads of a part

The bytes of a part, in the forms that a step has on both sides: `Zig`'s functions have a type argument that says
nothing (`Zig.Bytes T`), which these drop. -/

/-- `Zig.Bytes.item`. -/
def itemAt (bs : Array Zig.Byte) (len size : Nat) {w : Nat} (i : BitVec w) : Result (Array Zig.Byte) :=
  Zig.Bytes.item Unit (α := Unit) bs len size i

/-- `Zig.Bytes.option`. -/
def optionAt (size : Nat) (bs : Array Zig.Byte) : Result (Option (Array Zig.Byte)) :=
  Zig.Bytes.option (α := Unit) size bs

/-- `Zig.Bytes.errUnion`. -/
def errUnionAt (b : Nat) (d : Option Zig.ErrorDomain) (size align : Nat) (bs : Array Zig.Byte) :
    Result (Except Zig.ErrName (Array Zig.Byte)) :=
  Zig.Bytes.errUnion (α := Unit) b d size align bs

theorem part_extract (β α : Type) (bs : Array Zig.Byte) (off size : Nat) :
    Zig.Bytes.part β (α := α) bs off size = bs.extract off (off + size) := rfl

theorem get_decodeAt (β α : Type) {_ : Zig.Enc β} (bs : Array Zig.Byte) (off : Nat) :
    Zig.Bytes.get β (α := α) bs off = @Zig.Enc.decodeAt β _ bs off := rfl

theorem item_itemAt (β α : Type) (bs : Array Zig.Byte) (len size : Nat) {w : Nat} (i : BitVec w) :
    Zig.Bytes.item β (α := α) bs len size i = itemAt bs len size i := rfl

theorem option_optionAt (α : Type) (size : Nat) (bs : Array Zig.Byte) :
    Zig.Bytes.option (α := α) size bs = optionAt size bs := rfl

theorem errUnion_errUnionAt (α : Type) (b : Nat) (d : Option Zig.ErrorDomain) (size align : Nat)
    (bs : Array Zig.Byte) : Zig.Bytes.errUnion (α := α) b d size align bs = errUnionAt b d size align bs := rfl

/-- A `try` on a carried error union: each side decodes it again for the payload or the error. In the case of an error
and in that of a payload, decoding it is the value that it gave. -/
theorem errUnionAt_congr {β : Type} {b size align : Nat} {d : Option Zig.ErrorDomain} {bs : Array Zig.Byte}
    {k₁ k₂ : Except Zig.ErrName (Array Zig.Byte) → Result β}
    (he : ∀ n, errUnionAt b d size align bs = pure (.error n) → k₁ (.error n) = k₂ (.error n))
    (ho : ∀ v, errUnionAt b d size align bs = pure (.ok v) → k₁ (.ok v) = k₂ (.ok v)) :
    errUnionAt b d size align bs >>= k₁ = errUnionAt b d size align bs >>= k₂ :=
  bind_congr_result fun
    | .error n, h => he n h
    | .ok v, h => ho v h

theorem extract_part (bs : Array Zig.Byte) (off size : Nat) :
    (bs.extract off (off + size)).extract 0 size = bs.extract off (off + size) := by
  rw [Array.extract_extract, Nat.add_zero, Nat.min_self]

/-- A value decoded from the bytes of a part is the one decoded from the part's place. -/
theorem decodeAt_part {α : Type} {e : Zig.Enc α} {bs : Array Zig.Byte} {off fin : Nat} (h : off + e.size = fin) :
    @Zig.Enc.decodeAt α e (bs.extract off fin) 0 = @Zig.Enc.decodeAt α e bs off := by
  subst h
  unfold Zig.Enc.decodeAt
  rw [Array.extract_extract, Nat.add_zero, Nat.zero_add, Nat.min_self]

/-- A part of a carried type is its bytes. -/
theorem partVal_carried {rt : TyId} (h : (carriedTy? f rt).isSome = true) (v : Value) :
    partVal f rt v = pure v := by
  rw [partVal, ite_eq_left h]

/-- A part of a type of its own is decoded. -/
theorem partVal_value {rt : TyId} {α : Type} {enc : α → Value} {e : Zig.Enc α} (h : (carriedTy? f rt).isSome = false)
    (hd : hasDicts f = true) (hs : Stored f.noBody (f.types.size + 1) rt enc e) (bs : Array Zig.Byte) :
    partVal f rt (.bytes bs) = enc <$> @Zig.Enc.decodeAt α e bs 0 := by
  obtain ⟨d, hi, hv⟩ := hs.itemEnc hd
  rw [partVal, h]
  simp only [Bool.false_eq_true, ↓reduceIte, settled, hi, Zig.Bytes.get, Zig.Enc.decodeAt, hv.size, hv.decode]

/-- The size of a part of the type `t` by its dictionary. -/
def dictSize (f : Func) (t : TyId) : Nat := ((itemEnc? f t).map (·.size)).getD 0

theorem dictSize_eq {e : Zig.Enc Value} (h : itemEnc? f t = some e) : dictSize f t = e.size := by
  rw [dictSize, h]; rfl

theorem mapM_held {free : TyId → Bool} : ∀ (cs : List TyId) (encs : List (Zig.Enc Value)) (offs : List Nat)
    (bs : Array Zig.Byte), (cs.mapM fun c => (itemEnc? f c).map (heldEnc (free c))) = some encs →
    ((offs.zip encs).mapM fun part => (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) =
      pure ((offs.zip cs).map fun (o, c) => .bytes (bs.extract o (o + dictSize f c))) := by
  intro cs
  induction cs with
  | nil => intro encs offs bs h; cases h; simp
  | cons c cs ih =>
    intro encs offs bs h
    rw [List.mapM_cons] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 he
    cases offs with
    | nil => simp
    | cons o offs =>
      simp only [List.zip_cons_cons, List.mapM_cons, ih es offs bs hes, List.map_cons, dictSize_eq he0]
      show (pure (Value.bytes ((bs.extract o (o + e0.size)).extract 0 e0.size)) >>= _ : Result (List Value)) = _
      rw [extract_part]
      rfl

theorem field_ofList : ∀ (vs : List Value) (k : Nat) (v : Value), vs[k]? = some v →
    (Value.ofList vs).field k = pure v
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: vs, k + 1, v, h => field_ofList vs k v h

theorem structEncOf_decode {free : TyId → Bool} {l : Option Layout} {k : Nat} {cs : List TyId} {s : Zig.Enc Value}
    (h : structEncOf l k (cs.mapM fun c => (itemEnc? f c).map (heldEnc (free c))) = some s) (bs : Array Zig.Byte) :
    s.decode bs = pure (.ofList (((l.getD {}).offsets.toList.zip cs).map fun (o, c) =>
      Value.bytes (bs.extract o (o + dictSize f c)))) := by
  unfold structEncOf at h
  split at h
  · next hc =>
    split at h
    · split at h
      · cases h
        show (do pure (Value.ofList (← (List.zip _ _).mapM _)) : Result Value) = _
        rw [mapM_held _ _ _ _ hc]
        rfl
      · cases h
    · cases h
  · cases h

theorem opened_fields {cs : List TyId} (h : partTys? f t = some cs) (hs : (shell? f t).isSome = true)
    (bs : Array Zig.Byte) : opened f t (.bytes bs) =
      pure (.ofList ((((f.layouts[t]?).getD {}).offsets.toList.zip cs).map fun (o, c) =>
        .bytes (bs.extract o (o + dictSize f c)))) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
  simp only [opened, hs]
  unfold partTys? at h
  unfold shell? at hs
  split at h
  · next ht =>
    split at h
    · cases h
    · next hp =>
      cases h
      simp only [ht, hp, Bool.false_eq_true, ↓reduceIte] at hs
      refine structEncOf_decode (free := fun c => sliceFree f.noBody (f.types.size + 1) c)
        (k := _) (Eq.trans (congrArg _ ?_) hs) bs
      rw [List.mapM_map]
      rfl
  · next ht =>
    cases h
    simp only [ht] at hs
    exact structEncOf_decode (free := fun c => sliceFree f.noBody (f.types.size + 1) c) hs bs
  · cases h

/-- A field of a carried struct or tuple: the bytes at its place. -/
theorem carriedPart_field {ct c : TyId} {cs : List TyId} {idx off fin : Nat} (hu : carriedTy? f ct = some t)
    (h : partTys? f t = some cs) (hs : (shell? f.noBody t).isSome = true)
    (ho : ((f.layouts[t]?).getD {}).offsets.toList[idx]? = some off) (hc : cs[idx]? = some c)
    (hn : off + dictSize f c = fin) (rt : TyId) (bs : Array Zig.Byte) :
    carriedPart f rt (some ct) (pure (.bytes bs)) (.field idx) = partVal f rt (.bytes (bs.extract off fin)) := by
  subst hn
  have hun : unionTy f t = false ∧ untaggedUnion f t = false := by
    unfold partTys? at h
    split at h <;> simp_all [unionTy, untaggedUnion, tyOf]
  have hv := field_ofList ((((f.layouts[t]?).getD {}).offsets.toList.zip cs).map fun (o, c) =>
        .bytes (bs.extract o (o + dictSize f c))) idx (.bytes (bs.extract off (off + dictSize f c)))
    (by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (off, c))).2 ⟨ho, hc⟩]; rfl)
  simp only [carriedPart, Option.bind_some, hu, hun.1, hun.2, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [opened_fields (f := f.noBody) h hs bs]
  exact congrArg (· >>= partVal f rt) hv

/-! ### Items -/

theorem arrayEnc_held {e : Zig.Enc Value} {free : Bool} (len : Nat) (bs : Array Zig.Byte) :
    ((arrayEnc len (heldEnc free e)).decode bs : Result Value) =
      pure (.ofList ((List.range len).map fun i => .bytes (bs.extract (i * e.size) (i * e.size + e.size)))) := by
  show (fun v : Vector Value len => Value.ofList v.toList) <$> ((do
    let xs ← (Array.range len).mapM fun i =>
      (pure (.bytes ((bs.extract (i * e.size) ((i + 1) * e.size)).extract 0 e.size)) : Result Value)
    if h : xs.size = len then pure ⟨xs, h⟩ else throw .unspecified) : Result (Vector Value len)) = _
  rw [Array.mapM_pure, pure_bind, dite_eq_left (by simp), map_pure]
  simp only [Vector.toList, Array.toList_map, Array.toList_range, Nat.succ_mul, extract_part]

/-- An item of a carried array: the bytes at its place. -/
theorem carriedPart_item {ct c : TyId} {len k size : Nat} {s : Bool} (hu : carriedTy? f ct = some t)
    (h : f.types[t]? = some (.array len c s)) (hk : len + (if s then 1 else 0) = k)
    (hs : (shell? f.noBody t).isSome = true) (hn : dictSize f c = size) (rt : TyId) (bs : Array Zig.Byte)
    (i : BitVec 64) :
    carriedPart f rt (some ct) (pure (.bytes bs)) (.item (pure i)) =
      itemAt bs k size i >>= fun b => partVal f rt (.bytes b) := by
  subst hk hn
  obtain ⟨sh, hs⟩ := Option.isSome_iff_exists.1 hs
  have hs' := hs
  simp only [shell?, noBody_types, h] at hs'
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hs'
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
  have hz : dictSize f c = e.size := dictSize_eq he
  simp only [carriedPart, Option.bind_some, hu, pure_bind, opened, hs, arrayEnc_held, Value.item,
    Value.items?_ofList, hz]
  unfold Zig.index itemAt Zig.Bytes.item
  simp only [List.size_toArray, List.length_map, List.length_range]
  by_cases hi : i.toNat < len + (if s then 1 else 0)
  · rw [dite_eq_left hi, ite_eq_left hi, pure_bind, pure_bind]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    rfl
  · rw [dite_eq_right hi, ite_eq_right hi]
    rfl

/-! ### Optionals and error unions -/

/-- A carried optional opened: `null`, or the bytes of its payload. -/
def openedOption : Option (Array Zig.Byte) → Value
  | none => .optNone
  | some bs => .optSome (.bytes bs)

theorem optEnc_held {e : Zig.Enc Value} {free : Bool} (bs : Array Zig.Byte) :
    ((optEnc (heldEnc free e)).decode bs : Result Value) = openedOption <$> optionAt e.size bs := by
  show (fun | none => Value.optNone | some v => .optSome v) <$> ((match (bs[e.size]? : Option Zig.Byte) with
    | some (.int 0) => pure none
    | some (.int 1) => some <$> pure (.bytes (bs.extract 0 e.size))
    | some (.int _) => throw .illegal
    | _ => throw .unspecified) : Result (Option Value)) = _
  unfold optionAt Zig.Bytes.option
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; simp only [part_extract, Nat.zero_add]; rfl
  · next x h0 h1 h =>
    rw [h]
    have h0 : x ≠ 0 := fun hx => h0 (hx ▸ rfl)
    have h1 : x ≠ 1 := fun hx => h1 (hx ▸ rfl)
    simp only [h0, h1, ↓reduceIte]
    rfl
  · next h =>
    split
    · next x hx => exact (h x hx).elim
    · rfl

theorem opened_option {c : TyId} {size : Nat} (h : f.types[t]? = some (.optional c))
    (hp : (f.plainPtr c || f.plainSlice c) = false) (hs : (shell? f t).isSome = true) (hn : dictSize f c = size)
    (bs : Array Zig.Byte) : opened f t (.bytes bs) = openedOption <$> optionAt size bs := by
  subst hn
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
  simp only [opened, hs]
  simp only [Bool.or_eq_false_iff] at hp
  simp only [shell?, h, optEncOf, hp.1, hp.2, Bool.false_eq_true, ↓reduceIte] at hs
  by_cases hq : ptrOpt f t = true
  · simp only [hq, Bool.true_or, ↓reduceIte] at hs; cases hs
  by_cases hr : plainOpt f t = true
  · rcases hty : f.types[c]? with _ | ty
    rotate_left
    · cases ty
      all_goals
        simp only [hq, hr, hty, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hs
        first
        | cases hs; done
        | obtain ⟨e', he', hs⟩ := Option.bind_eq_some_iff.1 hs
          cases hs
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
          rw [optEnc_held, dictSize_eq he]
    · simp only [hq, hr, hty, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨e', he', hs⟩ := Option.bind_eq_some_iff.1 hs
      cases hs
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
      rw [optEnc_held, dictSize_eq he]
  · rcases hty : f.types[c]? with _ | ty
    rotate_left
    · cases ty <;> (simp only [hq, hr, hty, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_some_iff, reduceCtorEq, and_false, exists_false] at hs)
    · simp only [hq, hr, hty, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, reduceCtorEq,
        and_false, exists_false] at hs

theorem carriedPart_option {ct c : TyId} {size : Nat} (hu : carriedTy? f ct = some t)
    (h : f.types[t]? = some (.optional c)) (hp : (f.plainPtr c || f.plainSlice c) = false) (ha : ptrOpt f t = false)
    (hs : (shell? f.noBody t).isSome = true) (hn : dictSize f c = size) (rt : TyId) (bs : Array Zig.Byte) :
    carriedPart f rt (some ct) (pure (.bytes bs)) (.isSome false) = Value.bool <$> (·.isSome) <$> optionAt size bs ∧
    carriedPart f rt (some ct) (pure (.bytes bs)) (.isSome true) = Value.bool <$> (·.isNone) <$> optionAt size bs ∧
    carriedPart f rt (some ct) (pure (.bytes bs)) .optPayload =
      optionAt size bs >>= fun o => Zig.optPayload o >>= fun b => partVal f rt (.bytes b) := by
  have ho := opened_option (f := f.noBody) h hp hs hn bs
  simp only [carriedPart, Option.bind_some, hu, ha, pure_bind, ho, map_eq_pure_bind, bind_assoc]
  refine ⟨bind_congr fun o => ?_, bind_congr fun o => ?_, bind_congr fun o => ?_⟩ <;> cases o <;> rfl

/-- A carried error union opened: its error, or the bytes of its payload. -/
def openedErr : Except Zig.ErrName (Array Zig.Byte) → Value
  | .error n => .errErr n
  | .ok bs => .errOk (.bytes bs)

theorem errUnionEnc_held {b : Nat} {d : Option Zig.ErrorDomain} {e : Zig.Enc Value} {free : Bool}
    (bs : Array Zig.Byte) : ((errUnionEnc b d (heldEnc free e)).decode bs : Result Value) =
      openedErr <$> errUnionAt b d e.size e.align bs := by
  have base : (Zig.Enc.errorUnionWithW b (heldEnc free e)).decode bs = (do
      let (eo, po) := Zig.errUnionOffsetsW b e.size e.align
      match ← Zig.errOfBytesW b (bs.extract eo (eo + Zig.errCodeSize b)) with
      | none => pure (.ok (.bytes (bs.extract po (po + e.size))))
      | some n => pure (.error n) : Result (Except Zig.ErrName Value)) := by
    show (do
      let (eo, po) := Zig.errUnionOffsetsW b e.size e.align
      match ← Zig.errOfBytesW b (bs.extract eo (eo + Zig.errCodeSize b)) with
      | none => .ok <$> pure (.bytes ((bs.extract po (po + e.size)).extract 0 e.size))
      | some n => pure (.error n) : Result (Except Zig.ErrName Value)) = _
    simp only [extract_part]
    rfl
  unfold errUnionAt Zig.Bytes.errUnion
  cases d with
  | none =>
    show _ <$> (Zig.Enc.errorUnionWithW b (heldEnc free e)).decode bs = _
    rw [base]
    simp only [map_bind]
    refine bind_congr fun o => ?_
    cases o <;> rfl
  | some d =>
    have hd : (Zig.errorUnionEncW b d (heldEnc free e)).decode bs = (do
        let v ← (Zig.Enc.errorUnionWithW b (heldEnc free e)).decode bs
        match v with
        | .ok _ => pure v
        | .error e => if d.names.contains e then pure v else throw .unspecified : Result (Except Zig.ErrName Value)) := by
      unfold Zig.errorUnionEncW
      refine bind_congr fun v => ?_
      cases v <;> rfl
    show _ <$> (Zig.errorUnionEncW b d (heldEnc free e)).decode bs = _
    rw [hd, base]
    simp only [map_bind, bind_assoc]
    refine bind_congr fun o => ?_
    cases o with
    | none => rfl
    | some n =>
      simp only [pure_bind, Option.all_some]
      split <;> rfl

theorem opened_errUnion {s c : TyId} {b size align : Nat} {d : Option Zig.ErrorDomain}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : (shell? f t).isSome = true) (hd : errCodes? f s = some (b, d))
    (hn : (itemEnc? f c).map (fun e => (e.size, e.align)) = some (size, align)) (bs : Array Zig.Byte) :
    opened f t (.bytes bs) = openedErr <$> errUnionAt b d size align bs := by
  obtain ⟨sh, hs⟩ := Option.isSome_iff_exists.1 hs
  simp only [opened, hs]
  obtain ⟨e, he, hn⟩ := Option.map_eq_some_iff.1 hn
  cases hn
  simp only [shell?, h, errUnionEncOf, payloadOrNever, hd, he, Option.map_some] at hs
  split at hs
  · cases hs; exact errUnionEnc_held bs
  · cases hs

theorem carriedPart_errUnion {ct s c : TyId} {b size align : Nat} {d : Option Zig.ErrorDomain}
    (hu : carriedTy? f ct = some t) (h : f.types[t]? = some (.errorUnion s c))
    (hs : (shell? f.noBody t).isSome = true) (hd : errCodes? f s = some (b, d))
    (hn : (itemEnc? f c).map (fun e => (e.size, e.align)) = some (size, align)) (rt : TyId) (bs : Array Zig.Byte) :
    carriedPart f rt (some ct) (pure (.bytes bs)) (.isErr false) =
      Value.bool <$> Zig.isErr <$> errUnionAt b d size align bs ∧
    carriedPart f rt (some ct) (pure (.bytes bs)) (.isErr true) =
      Value.bool <$> Zig.isNonErr <$> errUnionAt b d size align bs ∧
    carriedPart f rt (some ct) (pure (.bytes bs)) .errPayload =
      (errUnionAt b d size align bs >>= fun u => Zig.unwrapPayload u >>= fun b => partVal f rt (.bytes b)) ∧
    carriedPart f rt (some ct) (pure (.bytes bs)) .errCode =
      Value.errName <$> (errUnionAt b d size align bs >>= Zig.unwrapErr) := by
  have ho := opened_errUnion (f := f.noBody) h hs hd hn bs
  simp only [carriedPart, Option.bind_some, hu, pure_bind, ho, map_eq_pure_bind, bind_assoc]
  refine ⟨bind_congr fun o => ?_, bind_congr fun o => ?_, bind_congr fun o => ?_, bind_congr fun o => ?_⟩ <;>
    cases o <;> rfl

attribute [air_sem] Value.toBytes_bytes loadCopy_copyAt part_extract get_decodeAt item_itemAt option_optionAt errUnion_errUnionAt
-- A look-up of a carried type (`carriedId`) in the type table, which it is past.
attribute [air_sem] List.getElem?_nil

end Air2Lean.Sem
