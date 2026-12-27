import Air2Lean.SemUnion
import Air2Lean.SemVec
import ZigLean.Mem.ErrWidthLemmas

/-!
# Errors, error unions and vectors in memory, in certificates

`Stored` (`Air2Lean/SemStruct.lean`) for the kinds whose dictionary has parameters beside the target's byte order
and pointer width: the interpreter's dictionary of the type (`encOf`) reads and writes the encodings as the generated
one does the values.

* Errors (`Stored.err`, `Stored.optErr`, `Stored.errUnion`, `Stored.errUnionAny`): at every width of the error integer
  (`--error-limit`) and over every payload; the 16-bit forms name the dictionaries of the default width.
* Vectors (`Stored.vec`): one rule for integer, float and `bool` lanes at every layout, from the dictionary that
  `vecLaneEnc` names.
-/

namespace Air2Lean.Sem

open Zig

variable {f : Func} {n : Nat} {t : TyId}

/-! ## Errors -/

theorem errDomain?_names (d : Zig.ErrorDomain) : errDomain? d.names = some d :=
  dite_eq_left ⟨d.unique, d.bounded⟩

/-- What the profile says of the storage of the error set `s`: errors of `b` bits, and the layout of such an
integer. -/
def errStored (f : Func) (b : Nat) (s : TyId) : Prop :=
  f.dialect.errorSetBits = b ∧ 0 < b ∧ b ≤ 32 ∧ (b = 16 ∨ f.dialect.bigEndian = false) ∧
    layoutOf f s = some (Zig.errCodeSize b, Zig.errCodeAlign b)

instance (f : Func) (b : Nat) (s : TyId) : Decidable (errStored f b s) := by unfold errStored; infer_instance

theorem errCodes?_declared {b : Nat} {s : TyId} {d : Zig.ErrorDomain} (h : f.types[s]? = some (.errorSet (some d.names)))
    (hb : errStored f b s) (hc : d.names.size ≤ Zig.errCapacity b) : errCodes? f s = some (b, some d) := by
  obtain ⟨rfl, hb⟩ := hb
  simp only [errCodes?, hb, h, hc, errDomain?_names, ↓reduceIte, Option.map_some, and_self]

theorem errCodes?_any {b : Nat} {s : TyId} (h : f.types[s]? = some (.errorSet none)) (hb : errStored f b s) :
    errCodes? f s = some (b, none) := by
  obtain ⟨rfl, hb⟩ := hb
  simp only [errCodes?, hb, h, ↓reduceIte, and_self]

/-- An error of a declared set. -/
theorem Stored.err {b : Nat} {d : Zig.ErrorDomain} (h : f.types[t]? = some (.errorSet (some d.names)))
    (hb : errStored f b t) (hc : d.names.size ≤ Zig.errCapacity b) (hn : d.names.isEmpty = false) :
    Stored f (n + 1) t Value.errName (Zig.errorEncW b d) :=
  .of_via (proj := fun | .errName n => some n | _ => none)
    (by simp only [encOf, h, errSetEncOf, errCodes?_declared h hb hc, hn, Bool.false_eq_true, ↓reduceIte]; rfl)
    fun _ => rfl

theorem Stored.err16 {d : Zig.ErrorDomain} (h : f.types[t]? = some (.errorSet (some d.names)))
    (hb : errStored f 16 t) (hc : d.names.size ≤ Zig.errCapacity 16) (hn : d.names.isEmpty = false) :
    Stored f (n + 1) t Value.errName (Zig.errorEnc d) :=
  errorEncW_sixteen d ▸ .err h hb hc hn

/-- An optional error of a declared set: `null` is the code 0. -/
theorem Stored.optErr {b : Nat} {c : TyId} {d : Zig.ErrorDomain} (h : f.types[t]? = some (.optional c))
    (hs : f.types[c]? = some (.errorSet (some d.names))) (hb : errStored f b c) (hc : d.names.size ≤ Zig.errCapacity b)
    (hn : d.names.isEmpty = false) (hr : errIntRepr f = true) (hl : (layoutOf f t == layoutOf f c) = true) :
    Stored f (n + 1) t (Value.ofOpt Value.errName) (Zig.optionalErrorEncW b d) := by
  have hp : f.plainPtr c = false := by simp [Func.plainPtr, plainPtrOf, hs]
  have hz : f.plainSlice c = false := by simp [Func.plainSlice, hs]
  have hi : (Value.ofOpt Value.errName : Option Zig.ErrName → Value) =
      fun | none => .optNone | some n => .optSome (.errName n) := funext fun a => by cases a <;> rfl
  rw [hi]
  refine .of_via (proj := fun
    | .optNone => some none
    | .optSome (.errName n) => some (some n)
    | _ => none) ?_ fun a => by cases a <;> rfl
  simp only [encOf, h, optEncOf, hp, hz, hs, Bool.false_eq_true, ↓reduceIte, optErr?, errCodes?_declared hs hb hc, hn, hr,
    hl, Bool.not_false, Bool.and_self, Option.map_some]
  rfl

theorem Stored.optErr16 {c : TyId} {d : Zig.ErrorDomain} (h : f.types[t]? = some (.optional c))
    (hs : f.types[c]? = some (.errorSet (some d.names))) (hb : errStored f 16 c) (hc : d.names.size ≤ Zig.errCapacity 16)
    (hn : d.names.isEmpty = false) (hr : errIntRepr f = true) (hl : (layoutOf f t == layoutOf f c) = true) :
    Stored f (n + 1) t (Value.ofOpt Value.errName) (Zig.optionalErrorEnc d) :=
  optionalErrorEncW_sixteen d ▸ .optErr h hs hb hc hn hr hl

/-! ## Error unions -/

/-- The dictionary of an error union over the payload's: what it reads and writes is the payload's. -/
theorem EncVia.errUnion {α : Type} {ok : Value → Prop} {enc : α → Value} {dv : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc dv e) (b : Nat) (d : Option Zig.ErrorDomain) :
    EncVia (fun | .errOk w => ok w | _ => True) (Value.ofExcept enc) (errUnionEnc b d dv)
      (match d with | some d => Zig.errorUnionEncW b d e | none => Zig.Enc.errorUnionWithW b e) := by
  have hdec : ∀ bs, (Zig.Enc.errorUnionWithW b dv).decode bs =
      Except.map enc <$> (Zig.Enc.errorUnionWithW b e).decode bs := fun bs => by
    simp only [Zig.Enc.errorUnionWithW, h.size, h.align, h.decode, map_bind]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> simp [Except.map]
  have hok : ∀ a, ok (enc a) → (Zig.Enc.errorUnionWithW b dv).encode (.ok (enc a)) =
      (Zig.Enc.errorUnionWithW b e).encode (.ok a) := fun a ha => by
    simp only [Zig.Enc.errorUnionWithW, h.size, h.align, h.encode a ha]
  have herr : ∀ n, (Zig.Enc.errorUnionWithW b dv).encode (.error n) = (Zig.Enc.errorUnionWithW b e).encode (.error n) :=
    fun n => by simp only [Zig.Enc.errorUnionWithW, h.size, h.align]
  have hsz : (Zig.Enc.errorUnionWithW b dv).size = (Zig.Enc.errorUnionWithW b e).size := by
    simp only [Zig.Enc.errorUnionWithW, h.size, h.align]
  have hal : (Zig.Enc.errorUnionWithW b dv).align = (Zig.Enc.errorUnionWithW b e).align := by
    simp only [Zig.Enc.errorUnionWithW, h.align]
  have hin : ∀ r : Except Zig.ErrName α, (fun | .ok v => .errOk v | .error n => .errErr n : Except Zig.ErrName Value → Value)
      (r.map enc) = Value.ofExcept enc r := fun r => by cases r <;> rfl
  cases d with
  | none =>
    refine ⟨hsz, hal, fun a ha => ?_, fun bs => ?_⟩
    · cases a with
      | ok a => exact hok a ha
      | error n => exact herr n
    · show _ <$> (Zig.Enc.errorUnionWithW b dv).decode bs = _
      rw [hdec, Functor.map_map]
      exact congrArg (· <$> _) (funext hin)
  | some d =>
    refine ⟨hsz, hal, fun a ha => ?_, fun bs => ?_⟩
    · cases a with
      | ok a => exact hok a ha
      | error n =>
        show (if d.names.contains n then (Zig.Enc.errorUnionWithW b dv).encode (.error n) else Array.replicate _ _) =
          if d.names.contains n then (Zig.Enc.errorUnionWithW b e).encode (.error n) else Array.replicate _ _
        rw [herr, hsz]
    · show _ <$> ((Zig.Enc.errorUnionWithW b dv).decode bs >>= _) = _ <$> ((Zig.Enc.errorUnionWithW b e).decode bs >>= _)
      rw [hdec, bind_map_left, map_bind, map_bind]
      refine congrArg _ (funext fun r => ?_)
      cases r with
      | ok a => rfl
      | error n => simp only [Except.map]; split <;> rfl

theorem Stored.errUnionOf {α : Type} {b : Nat} {s c : TyId} {o : Option Zig.ErrorDomain} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : errCodes? f s = some (b, o))
    (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW b e).size, (Zig.Enc.errorUnionWithW b e).align)) = true)
    (hc : Stored f n c enc e) :
    Stored f (n + 1) t (Value.ofExcept enc)
      (match o with | some d => Zig.errorUnionEncW b d e | none => Zig.Enc.errorUnionWithW b e) := by
  obtain ⟨dv, hd, hv⟩ := hc
  have he := hv.errUnion b o
  have hsz : (errUnionEnc b o dv).size = (Zig.Enc.errorUnionWithW b e).size := by rw [he.size]; cases o <;> rfl
  have hal : (errUnionEnc b o dv).align = (Zig.Enc.errorUnionWithW b e).align := by rw [he.align]; cases o <;> rfl
  refine ⟨errUnionEnc b o dv, ?_, he.size, he.align, fun a ha => he.encode a ?_, he.decode⟩
  · simp only [encOf, h, errUnionEncOf, hs, hd, hv.size, hz, hsz, hal, hl, Bool.and_self, ↓reduceIte]
  · cases a with
    | ok a => simpa only [Value.ofExcept, valOkIn, h] using ha
    | error _ => trivial

/-- An error union of a declared set. -/
theorem Stored.errUnion {α : Type} {b : Nat} {s c : TyId} {d : Zig.ErrorDomain} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet (some d.names)))
    (hb : errStored f b s) (hn : d.names.size ≤ Zig.errCapacity b) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW b e).size, (Zig.Enc.errorUnionWithW b e).align)) = true)
    (hc : Stored f n c enc e) : Stored f (n + 1) t (Value.ofExcept enc) (Zig.errorUnionEncW b d e) :=
  .errUnionOf (o := some d) h (errCodes?_declared hs hb hn) hz hl hc

theorem Stored.errUnion16 {α : Type} {s c : TyId} {d : Zig.ErrorDomain} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet (some d.names)))
    (hb : errStored f 16 s) (hn : d.names.size ≤ Zig.errCapacity 16) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW 16 e).size, (Zig.Enc.errorUnionWithW 16 e).align)) = true)
    (hc : Stored f n c enc e) : Stored f (n + 1) t (Value.ofExcept enc) (Zig.errorUnionEnc d e) :=
  errorUnionEncW_sixteen d e ▸ .errUnion h hs hb hn hz hl hc

/-- An error union of `anyerror` or an inferred set. -/
theorem Stored.errUnionAny {α : Type} {b : Nat} {s c : TyId} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet none))
    (hb : errStored f b s) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW b e).size, (Zig.Enc.errorUnionWithW b e).align)) = true)
    (hc : Stored f n c enc e) : Stored f (n + 1) t (Value.ofExcept enc) (Zig.Enc.errorUnionWithW b e) :=
  .errUnionOf (o := none) h (errCodes?_any hs hb) hz hl hc

theorem Stored.errUnionAny16 {α : Type} {s c : TyId} {enc : α → Value} {e : Zig.Enc α}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet none))
    (hb : errStored f 16 s) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW 16 e).size, (Zig.Enc.errorUnionWithW 16 e).align)) = true)
    (hc : Stored f n c enc e) : Stored f (n + 1) t (Value.ofExcept enc) (Zig.Enc.errorUnionWith e) :=
  errorUnionWithW_sixteen e ▸ .errUnionAny h hs hb hz hl hc

/-! ## Vectors -/

/-- Reading each lane's value back. -/
theorem mapM_proj {α : Type} {inj : α → Value} {proj : Value → Option α} (h : ∀ a, proj (inj a) = some a) :
    ∀ xs : List α, (xs.map inj).mapM proj = some xs
  | [] => rfl
  | x :: xs => by simp [h, mapM_proj h xs]

/-- A vector, whatever its lanes and its layout: `e` is the dictionary of the lanes' Lean type that `vecLaneEnc`
names. -/
theorem Stored.vec {α : Type} {len : Nat} {c : TyId} {inj : α → Value} (proj : Value → Option α)
    {e : Zig.Enc (Zig.Vec α len)} (h : f.types[t]? = some (.vector len c))
    (he : vecLaneEnc f (f.layouts[t]?.getD {}) len c = some (vecEnc len e inj proj))
    (hl : (layoutOf f t == some (e.size, e.align)) = true) (hp : ∀ a, proj (inj a) = some a) :
    Stored f (n + 1) t (Value.ofVec inj) e := by
  refine .of_via (proj := fun w => match w.items?.bind (·.mapM proj) with
    | some xs => if h : xs.length = len then some ⟨⟨xs.toArray, by simpa using h⟩⟩ else none
    | none => none) ?_ fun a => ?_
  · simp only [encOf, h, vecEncOf, he]
    exact ite_eq_left hl
  · simp only [Value.ofVec, Value.items?_ofList, Option.bind_some, mapM_proj hp]
    simp

theorem intLane_int (s : Bool) (w : Nat) (x : BitVec w) : intLane w (.int s w x) = some x := by simp [intLane]
theorem floatLane_float (fmt : FloatFmt) (x : Zig.Float fmt) : floatLane fmt (.float fmt x) = some x := by
  simp [floatLane]
theorem boolLane_bool (x : Bool) : boolLane (.bool x) = some x := rfl

end Air2Lean.Sem
