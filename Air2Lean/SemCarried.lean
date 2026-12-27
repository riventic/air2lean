import Air2Lean.SemStored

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
* `carriedPart_*`: a read of a part gives its bytes or the value decoded from them (`Zig.Bytes.part`, `Zig.Bytes.item`,
  `Zig.Bytes.get`).
-/

namespace Air2Lean.Sem

open Zig

/-- The bytes of a carried value. -/
def Value.toBytes : Value → Array Zig.Byte
  | .bytes bs => bs
  | _ => #[]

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

attribute [air_sem] Value.toBytes loadCopy_copyAt

end Air2Lean.Sem
