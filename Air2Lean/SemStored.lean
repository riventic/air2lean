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

section
variable {β : Type} (b : Nat) (p : Zig.Enc β)

theorem errUnionW_size : (Zig.Enc.errorUnionWithW b p).size = Zig.errUnionSizeW b p.size p.align := rfl

theorem errUnionW_align : (Zig.Enc.errorUnionWithW b p).align = Nat.max p.align (Zig.errCodeAlign b) := rfl

theorem errUnionW_ok (x : β) : (Zig.Enc.errorUnionWithW b p).encode (.ok x) =
    Zig.writeBytes (Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b p.size p.align) .undef)
      (Zig.errUnionOffsetsW b p.size p.align).1 (Zig.errBytesW b none))
      (Zig.errUnionOffsetsW b p.size p.align).2 (p.encode x) := rfl

theorem errUnionW_error (n : Zig.ErrName) : (Zig.Enc.errorUnionWithW b p).encode (.error n) =
    Zig.writeBytes (Array.replicate (Zig.errUnionSizeW b p.size p.align) .undef)
      (Zig.errUnionOffsetsW b p.size p.align).1 (Zig.errBytesW b (some n)) := rfl

theorem errUnionW_decode (bs : Array Zig.Byte) : (Zig.Enc.errorUnionWithW b p).decode bs =
    (Zig.errOfBytesW b (bs.extract (Zig.errUnionOffsetsW b p.size p.align).1
        ((Zig.errUnionOffsetsW b p.size p.align).1 + Zig.errCodeSize b)) >>= fun r => match r with
      | none => .ok <$> p.decode (bs.extract (Zig.errUnionOffsetsW b p.size p.align).2
          ((Zig.errUnionOffsetsW b p.size p.align).2 + p.size))
      | some n => pure (.error n)) := rfl

end

/-- The dictionary of an error union over the payload's: what it reads and writes is the payload's. -/
theorem EncVia.errUnion {α : Type} {ok : Value → Prop} {enc : α → Value} {dv : Zig.Enc Value} {e : Zig.Enc α}
    (h : EncVia ok enc dv e) (b : Nat) (d : Option Zig.ErrorDomain) :
    EncVia (fun | .errOk w => ok w | _ => True) (Value.ofExcept enc) (errUnionEnc b d dv)
      (match (generalizing := false) d with
        | some d => Zig.errorUnionEncW b d e
        | none => Zig.Enc.errorUnionWithW b e) := by
  have hdec : ∀ bs, (Zig.Enc.errorUnionWithW b dv).decode bs =
      Except.map enc <$> (Zig.Enc.errorUnionWithW b e).decode bs := fun bs => by
    rw [errUnionW_decode, errUnionW_decode, h.size, h.align, map_bind]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none =>
      show Except.ok <$> dv.decode _ = Except.map enc <$> Except.ok <$> e.decode _
      rw [h.decode, Functor.map_map, Functor.map_map]; rfl
    | some n => simp [Except.map]
  have hok : ∀ a, ok (enc a) → (Zig.Enc.errorUnionWithW b dv).encode (.ok (enc a)) =
      (Zig.Enc.errorUnionWithW b e).encode (.ok a) := fun a ha => by
    rw [errUnionW_ok, errUnionW_ok, h.size, h.align, h.encode a ha]
  have herr : ∀ n, (Zig.Enc.errorUnionWithW b dv).encode (.error n) = (Zig.Enc.errorUnionWithW b e).encode (.error n) :=
    fun n => by rw [errUnionW_error, errUnionW_error, h.size, h.align]
  have hsz : (Zig.Enc.errorUnionWithW b dv).size = (Zig.Enc.errorUnionWithW b e).size := by
    rw [errUnionW_size, errUnionW_size, h.size, h.align]
  have hal : (Zig.Enc.errorUnionWithW b dv).align = (Zig.Enc.errorUnionWithW b e).align := by
    rw [errUnionW_align, errUnionW_align, h.align]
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
      (match (generalizing := false) o with
        | some d => Zig.errorUnionEncW b d e
        | none => Zig.Enc.errorUnionWithW b e) := by
  obtain ⟨dv, hd, hv⟩ := hc
  have he := hv.errUnion b o
  have hsz : (errUnionEnc b o dv).size = (Zig.Enc.errorUnionWithW b e).size := by rw [he.size]; cases o <;> rfl
  have hal : (errUnionEnc b o dv).align = (Zig.Enc.errorUnionWithW b e).align := by rw [he.align]; cases o <;> rfl
  refine ⟨errUnionEnc b o dv, ?_, he.size, he.align, fun a ha => he.encode a ?_, he.decode⟩
  · simp only [encOf, h, errUnionEncOf, payloadOrNever, hs, hd, hv.size, hz, hsz, hal, hl, Bool.and_self, ↓reduceIte]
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
  · obtain ⟨⟨xs, hx⟩⟩ := a
    simp [Value.ofVec, Value.items?_ofList, mapM_proj hp, hx]

theorem intLane_int (s : Bool) (w : Nat) (x : BitVec w) : intLane w (.int s w x) = some x := by simp [intLane]
theorem floatLane_float (fmt : FloatFmt) (x : Zig.Float fmt) : floatLane fmt (.float fmt x) = some x := by
  simp [floatLane]
theorem boolLane_bool (x : Bool) : boolLane (.bool x) = some x := rfl

/-! ## Tagged unions

The fields of a union in memory go one after the other, as its values do (`TypedAlts`). `parts` and `decs` are what
the generated arms (`Zig.Enc.Arms`) write for, and read at, the tag of a field; `k` puts a payload into the
constructor. A `void` payload writes nothing. -/

/-- What is written at `o`, then at `p`. -/
theorem fields_empty (s o p : Nat) (b : Array Zig.Byte) :
    Zig.Enc.fields s [(o, b), (p, #[])] = Zig.Enc.fields s [(o, b)] := by
  simp only [Zig.Enc.fields, List.foldl_cons, List.foldl_nil]
  rw [Zig.writeBytes_eq _ p]
  apply Array.ext'
  simp
  exact List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_max_right ..)

def partsLast {α : Type} (p : α → List (Nat × Array Zig.Byte)) (a : α) : List (Nat × Array Zig.Byte) := p a

def partsCons {α β : Type} (p : α → List (Nat × Array Zig.Byte)) (ps : β → List (Nat × Array Zig.Byte)) :
    α ⊕ β → List (Nat × Array Zig.Byte)
  | .inl a => p a
  | .inr b => ps b

def armLast {α σ : Type} (g : Value) (d : Array Zig.Byte → Zig.Result α) (k : α → σ) (v : Value)
    (bs : Array Zig.Byte) : Zig.Result σ :=
  if g = v then do pure (k (← d bs)) else throw .illegal

def armCons {α β σ : Type} (g : Value) (d : Array Zig.Byte → Zig.Result α)
    (ds : (β → σ) → Value → Array Zig.Byte → Zig.Result σ) (k : α ⊕ β → σ) (v : Value) (bs : Array Zig.Byte) :
    Zig.Result σ :=
  if g = v then do pure (k (.inl (← d bs))) else ds (fun b => k (.inr b)) v bs

/-- One field: its payload at the offset `po` through the dictionary of its type. -/
structure StoredArm {α : Type} (f : Func) (n po : Nat) (c : TyId) (enc : α → Value)
    (p : α → List (Nat × Array Zig.Byte)) (dec : Array Zig.Byte → Zig.Result α) (d : Zig.Enc Value) : Prop where
  dict : encOf f n c = some d
  parts : ∀ a, valOkIn f n c (enc a) = true → ∀ s o b,
    Zig.Enc.fields s [(o, b), (po, d.encode (enc a))] = Zig.Enc.fields s ((o, b) :: p a)
  decode : ∀ bs, @Zig.Enc.decodeAt _ d bs po = enc <$> dec bs

theorem StoredArm.payload {α : Type} {po : Nat} {c : TyId} {enc : α → Value} {e : Zig.Enc α} (h : Stored f n c enc e) :
    ∃ d, StoredArm f n po c enc (fun a => [(po, e.encode a)]) (fun bs => @Zig.Enc.decodeAt _ e bs po) d := by
  obtain ⟨d, hd, hv⟩ := h
  refine ⟨d, hd, fun a ha _ _ _ => by rw [hv.encode a ha], fun bs => ?_⟩
  show d.decode (bs.extract po (po + d.size)) = enc <$> e.decode (bs.extract po (po + e.size))
  rw [hv.size, hv.decode]

theorem StoredArm.unit {po : Nat} {c : TyId} (h : f.types[c]? = some .void) :
    ∃ d, StoredArm f (n + 1) po c (fun _ : Unit => Value.void) (fun _ => []) (fun _ => pure ()) d := by
  obtain ⟨d, hd, hv⟩ := Stored.void (n := n) h
  refine ⟨d, hd, fun a ha s o b => ?_, fun bs => hv.decode _⟩
  rw [hv.encode a ha]
  exact fields_empty s o po b

/-- The rest of a union's decoding (`unionEnc`) once its tag is `g`. -/
def unionDec (po : Nat) (ds : List (Value × Zig.Enc Value)) (bs : Array Zig.Byte) (g : Value) : Zig.Result Value :=
  match ds.find? (·.1 == g) with
  | some (_, d) => do pure (.ofList [g, ← @Zig.Enc.decodeAt Value d bs po])
  | none => throw .illegal

/-- The fields `alts` of a union in memory. -/
structure StoredAlts {τ : Type} (f : Func) (n po : Nat) (alts : List (Value × TyId)) (encs : τ → Value)
    (parts : τ → List (Nat × Array Zig.Byte))
    (decs : ∀ {σ : Type}, (τ → σ) → Value → Array Zig.Byte → Zig.Result σ) (ds : List (Value × Zig.Enc Value)) :
    Prop where
  dicts : alts.mapM (fun a => (encOf f n a.2).map fun d => (a.1, d)) = some ds
  pair : ∀ x, ∃ a ∈ alts, ∃ v, encs x = .ofList [a.1, v]
  parts : ∀ x, altsOk f n alts (encs x) = true → ∃ g v a, encs x = .ofList [g, v] ∧
    ds.find? (·.1 == g) = some a ∧
    ∀ s o b, Zig.Enc.fields s [(o, b), (po, a.2.encode v)] = Zig.Enc.fields s ((o, b) :: parts x)
  decode : ∀ {σ : Type} (k : τ → σ) (enc : σ → Value), (∀ x, enc (k x) = encs x) → ∀ g bs,
    unionDec po ds bs g = enc <$> decs k g bs
  range : ∀ {σ : Type} (k : τ → σ) g bs v, (decs k g bs).run = some (.ok v) → ∃ x, k x = v

theorem StoredArm.pure_decode {α σ : Type} {po : Nat} {c : TyId} {enc : α → Value}
    {p : α → List (Nat × Array Zig.Byte)} {dec : Array Zig.Byte → Zig.Result α} {d : Zig.Enc Value}
    (h : StoredArm f n po c enc p dec d) {g : Value} {k : α → σ} {encσ : σ → Value}
    (hk : ∀ a, encσ (k a) = .ofList [g, enc a]) (bs : Array Zig.Byte) :
    (do pure (.ofList [g, ← @Zig.Enc.decodeAt Value d bs po]) : Zig.Result Value) =
      encσ <$> (do pure (k (← dec bs)) : Zig.Result σ) := by
  rw [h.decode]
  simp [hk]

theorem bind_pure_range {α σ : Type} {x : Zig.Result α} {k : α → σ} {v : σ}
    (h : (do pure (k (← x)) : Zig.Result σ).run = some (.ok v)) : ∃ a, k a = v := by
  have h : (x >>= fun a => pure (k a)).run = some (.ok v) := h
  cases hx : x.run with
  | none => rw [ExceptT.run_bind, hx] at h; cases h
  | some r =>
    cases r with
    | error _ => rw [ExceptT.run_bind, hx] at h; cases h
    | ok a => rw [ExceptT.run_bind, hx] at h; cases h; exact ⟨a, rfl⟩

theorem StoredAlts.last {α : Type} {po : Nat} {c : TyId} {g : Value} {enc : α → Value}
    {p : α → List (Nat × Array Zig.Byte)} {dec : Array Zig.Byte → Zig.Result α}
    (h : ∃ d, StoredArm f n po c enc p dec d) :
    ∃ ds, StoredAlts f n po [(g, c)] (encLast g enc) (partsLast p) (armLast g dec) ds := by
  obtain ⟨d, h⟩ := h
  refine ⟨[(g, d)], by simp [h.dict], fun x => ⟨_, List.mem_singleton_self _, _, rfl⟩, fun x hx => ?_, fun k enc hk v bs => ?_,
    fun k v bs w hw => ?_⟩
  · refine ⟨g, enc x, (g, d), rfl, by simp, h.parts x ?_⟩
    simp only [altsOk] at hx
    split at hx
    · exact (Bool.and_eq_true_iff.1 hx).2
    · cases hx
  · by_cases hg : g = v
    · subst hg
      simp only [unionDec, List.find?_cons, beq_self_eq_true, armLast]
      exact h.pure_decode hk bs
    · simp [unionDec, armLast, hg]
  · simp only [armLast] at hw
    split at hw
    · exact bind_pure_range hw
    · cases hw

theorem StoredAlts.cons {α β : Type} {po : Nat} {c : TyId} {g : Value} {enc : α → Value}
    {p : α → List (Nat × Array Zig.Byte)} {dec : Array Zig.Byte → Zig.Result α} {alts : List (Value × TyId)}
    {encs : β → Value} {ps : β → List (Nat × Array Zig.Byte)}
    {decs : ∀ {σ : Type}, (β → σ) → Value → Array Zig.Byte → Zig.Result σ}
    (h : ∃ d, StoredArm f n po c enc p dec d) (hs : ∃ ds, StoredAlts f n po alts encs ps decs ds)
    (hg : (alts.all fun a => decide (g ≠ a.1)) = true) :
    ∃ ds, StoredAlts f n po ((g, c) :: alts) (encCons g enc encs) (partsCons p ps) (armCons g dec decs) ds := by
  obtain ⟨d, h⟩ := h
  obtain ⟨ds, hs⟩ := hs
  refine ⟨(g, d) :: ds, by simp [h.dict, hs.dicts], fun x => ?_, fun x hx => ?_, fun k encσ hk v bs => ?_,
    fun k v bs w hw => ?_⟩
  · cases x with
    | inl a => exact ⟨_, List.mem_cons_self .., _, rfl⟩
    | inr b =>
      obtain ⟨a, ha, v, hv⟩ := hs.pair b
      exact ⟨a, List.mem_cons_of_mem _ ha, v, hv⟩
  · cases x with
    | inl a =>
      refine ⟨g, enc a, (g, d), rfl, by simp, h.parts a ?_⟩
      have hx : (if g = g then _ else _) = true := hx
      rw [ite_eq_left rfl] at hx
      exact (Bool.and_eq_true_iff.1 hx).2
    | inr b =>
      obtain ⟨a, ha, w, hw⟩ := hs.pair b
      have hne : g ≠ a.1 := of_decide_eq_true (List.all_eq_true.1 hg a ha)
      have hx : altsOk f n ((g, c) :: alts) (encs b) = true := hx
      have hf : g ≠ (encs b).first := by rw [hw]; exact hne
      simp only [altsOk, ite_eq_right hf] at hx
      obtain ⟨g', v, e, he, hfind, hp⟩ := hs.parts b hx
      refine ⟨g', v, e, he, ?_, hp⟩
      have hg' : g ≠ g' := by rw [he] at hf; exact hf
      simp only [List.find?_cons, beq_eq_false_iff_ne.2 hg', hfind]
  · by_cases hv : g = v
    · subst hv
      simp only [unionDec, List.find?_cons, beq_self_eq_true, armCons]
      exact h.pure_decode (k := fun a => k (.inl a)) (fun a => hk (.inl a)) bs
    · simp only [unionDec, List.find?_cons, beq_eq_false_iff_ne.2 hv, armCons, ite_eq_right hv]
      exact hs.decode (fun b => k (.inr b)) encσ (fun b => hk (.inr b)) v bs
  · simp only [armCons] at hw
    split at hw
    · obtain ⟨a, ha⟩ := bind_pure_range (k := fun a => k (.inl a)) hw
      exact ⟨_, ha⟩
    · obtain ⟨b, hb⟩ := hs.range _ v bs w hw
      exact ⟨_, hb⟩

/-- Items without an image under `g` are no items of a list that `g` maps. -/
theorem Option.mapM_filter {α β : Type} {g : α → Option β} {p : α → Bool}
    (hp : ∀ x y, g x = some y → p x = true) :
    ∀ {l : List α} {ys : List β}, l.mapM g = some ys → (l.filter p).mapM g = some ys
  | [], _, h => h
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.filter_cons_of_pos (hp x y hy), List.mapM_cons, hy, mapM_filter hp hz]
    exact h

/-- A type with a dictionary has values. -/
theorem inhabited_of_encOf {c : TyId} {e : Zig.Enc Value} (h : encOf f n c = some e) :
    uninhabitedTy f.types c = false := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold uninhabitedTy
    cases hc : f.types[c]? with
    | none => rfl
    | some ty => cases ty with
      | noreturn => simp [encOf, hc] at h
      | _ => rfl

/-- The dictionaries of the fields of a union, by `unionAlts?`: all of them are parts (`unionParts`). -/
theorem unionAlts?_dicts {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {ds : List (Value × Zig.Enc Value)}
    (h : f.types[t]? = some (.union name layout (some tag) fields)) (ha : unionAlts? f t = some alts)
    (hs : alts.mapM (fun a => (encOf f n a.2).map fun d => (a.1, d)) = some ds) :
    ((unionParts f fields).mapM fun ((_, ft), k) =>
      (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e)) = some ds := by
  have hty : tyOf f t = .union name layout (some tag) fields := by simp [tyOf, h]
  simp only [unionAlts?, hty] at ha
  have key : ∀ (l : List (String × TyId)) (i : Nat) (alts : List (Value × TyId)),
      (∀ j, l[j]? = fields[i + j]?) →
      ((List.range' i l.length).mapM fun k =>
        (unionTagVal? f t k).bind fun g => (fields[k]?).map fun ft => (g, ft.2)) = some alts →
      ((l.zipIdx i).mapM fun ((_, ft), k) =>
        (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e)) =
        alts.mapM fun a => (encOf f n a.2).map fun d => (a.1, d) := by
    intro l
    induction l with
    | nil => intro i alts _ hm; cases hm; rfl
    | cons x l ih =>
      intro i alts hl hm
      have hx : fields[i]? = some x := by simpa using (hl 0).symm
      simp only [List.length_cons, List.range'_succ, List.mapM_cons, hx, Option.map_some, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hm
      obtain ⟨p, ⟨g, hg, hp⟩, as, has, hr⟩ := hm
      cases hp
      cases hr
      have hi := ih (i + 1) as (fun j => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hl (j + 1)) has
      simp only [List.zipIdx_cons, List.mapM_cons, hg, Option.bind_some, hi]
  have := key fields.toList 0 alts (fun j => by simp) (by simpa [List.range_eq_range'] using ha)
  have hall : (fields.zipIdx.toList.mapM fun ((_, ft), k) =>
      (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e)) = some ds := by
    rw [← hs]; simpa using this
  refine Option.mapM_filter (fun x y hx => ?_) hall
  obtain ⟨_, _, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨_, hx, _⟩ := Option.map_eq_some_iff.1 hx
  simp [inhabited_of_encOf hx]

/-- A tagged union in memory: the generated dictionary over its arms (`Zig.Enc.tagged`). The hypotheses about the
generated type are one equation per constructor. A value with an undefined payload is none of the type. -/
theorem Stored.union {σ τ T : Type} {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {to po size align : Nat} {enc : σ → Value} {encs : τ → Value}
    {parts : τ → List (Nat × Array Zig.Byte)}
    {decs : ∀ {σ : Type}, (τ → σ) → Value → Array Zig.Byte → Zig.Result σ} {ofSum : τ → σ}
    {tagInj : T → Value} {te : Zig.Enc T} {tagOf : σ → T} {arms : Zig.Enc.Arms σ T}
    (h : f.types[t]? = some (.union name layout (some tag) fields)) (ha : unionAlts? f t = some alts)
    (hu : unionTy f t = true) (ho : unionOffsets? f t = some (to, po)) (hl : layoutOf f t = some (size, align))
    (ht : Stored f (n + 1) tag tagInj te) (hs : ∃ ds, StoredAlts f (n + 1) po alts encs parts decs ds)
    (henc : ∀ x, enc (ofSum x) = encs x) (hsum : ∀ v, (enc v).hasCount 2 = true → ∃ x, ofSum x = v)
    (htag : ∀ x, tagInj (tagOf (ofSum x)) = (encs x).first) (hparts : ∀ x, arms.parts (ofSum x) = parts x)
    (hdec : ∀ g bs, arms.decode g bs = decs ofSum (tagInj g) bs) :
    Stored f (n + 2) t enc (Zig.Enc.tagged size align to te tagOf arms) := by
  obtain ⟨dt, hdt, hte⟩ := ht
  obtain ⟨ds, hs⟩ := hs
  refine ⟨unionEnc size align to po dt ds, ?_, rfl, rfl, fun v hv => ?_, fun bs => ?_⟩
  · show encOf f (n + 1 + 1) t = _
    rw [encOf]
    simp only [h]
    rw [ite_eq_left hu, hdt, ho, hl, unionAlts?_dicts h ha hs.dicts]
    rfl
  · have hc : (enc v).hasCount 2 = true := by
      have hw := hv
      simp only [valOkIn, h, Bool.and_eq_true] at hw
      exact hw.2.1
    obtain ⟨x, rfl⟩ := hsum v hc
    have hok : valOkIn f (n + 1) tag (encs x).first = true := by
      have hw := hv
      rw [henc] at hw
      obtain ⟨a, -, w, he⟩ := hs.pair x
      simp only [valOkIn, h, he, Value.items?_ofList, Option.getD_some, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true] at hw
      rw [he]; exact hw.2.2.1
    rw [valOkIn_union h ha, henc] at hv
    obtain ⟨g, w, a, he, hf, hp⟩ := hs.parts x hv
    have hg : tagInj (tagOf (ofSum x)) = g := by rw [htag, he]; rfl
    have ht := hte.encode (tagOf (ofSum x)) (by rw [htag]; exact hok)
    rw [Zig.Enc.tagged_encode, hparts, henc, he, ← ht, hg, ← hp]
    have he : (unionEnc size align to po dt ds).encode (.ofList [g, w]) = match ds.find? (·.1 == g) with
      | some a => Zig.Enc.fields size [(to, dt.encode g), (po, a.2.encode w)]
      | none => Array.replicate size .undef := by
      show (match (Value.ofList [g, w]).items? with
        | some [tag, _] => match ds.find? fun a : Value × Zig.Enc Value => a.1 == tag with
          | some (_, e) => (structEnc size align [(to, dt), (po, e)]).encode (.ofList [g, w])
          | none => Array.replicate size .undef
        | _ => Array.replicate size .undef) = _
      rw [Value.items?_ofList]
      dsimp only
      cases ds.find? (·.1 == g) with
      | none => rfl
      | some a =>
        show (match (Value.ofList [g, w]).items? with
          | some vs => Zig.Enc.fields size (([(to, dt), (po, a.2)].zip vs).map
              fun x : (Nat × Zig.Enc Value) × Value => (x.1.1, x.1.2.encode x.2))
          | none => Array.replicate size .undef) = _
        rw [Value.items?_ofList]; rfl
    rw [he, hf]
  · rw [Zig.Enc.tagged_decode, map_bind]
    have hd : (unionEnc size align to po dt ds).decode bs =
      dt.decode (bs.extract to (to + dt.size)) >>= unionDec po ds bs := rfl
    have ht : @Zig.Enc.decodeAt _ te bs to = te.decode (bs.extract to (to + te.size)) := rfl
    rw [hd, ht, hte.decode, hte.size, bind_map_left]
    refine congrArg _ (funext fun g => ?_)
    rw [hdec]
    exact hs.decode ofSum enc henc (tagInj g) bs

/-- What `Zig.load` gives is what the dictionary reads from some bytes. -/
theorem load_range {α : Type} {e : Zig.Enc α} {Q : α → Prop} (h : ∀ bs v, (e.decode bs).run = some (.ok v) → Q v)
    {al : Nat} {p : Zig.Ptr} {m : Zig.Mem} {r : α × Zig.Mem}
    (hr : ((@Zig.load α e al p).run m).run = some (.ok r)) : Q r.1 := by
  have hd : ∀ blocks bs v, (@Zig.decodeLoad α e blocks bs).run = some (.ok v) → Q v := fun blocks bs v hv => by
    simp only [Zig.decodeLoad, ExceptT.run_mk] at hv
    split at hv
    · split at hv
      · exact h _ _ hv
      · cases hv
    · exact h _ _ hv
  have hr : ((Zig.loadBytes p e.size al).run m >>= fun s =>
      @Zig.decodeLoad α e s.2.blocks s.1 >>= fun v => pure (v, s.2)).run = some (.ok r) := hr
  rw [ExceptT.run_bind] at hr
  cases hb : ((Zig.loadBytes p e.size al).run m).run with
  | none => rw [hb] at hr; cases hr
  | some s =>
    rw [hb] at hr
    cases s with
    | error _ => cases hr
    | ok s =>
      have hr : (@Zig.decodeLoad α e s.2.blocks s.1 >>= fun v => pure (v, s.2)).run = some (.ok r) := hr
      rw [ExceptT.run_bind] at hr
      cases hv : (@Zig.decodeLoad α e s.2.blocks s.1).run with
      | none => rw [hv] at hr; cases hr
      | some v =>
        rw [hv] at hr
        cases v with
        | error _ => cases hr
        | ok v => cases hr; exact hd _ _ _ hv

/-- A tagged union that a load gives has a defined payload: it is the encoding of a value of the sum of the
payloads. The hypotheses are `Stored.union`'s. -/
theorem Stored.unionRange {σ τ T : Type} {name layout : String} {tag : TyId} {fields : Array (String × TyId)}
    {alts : List (Value × TyId)} {to po size align : Nat} {enc : σ → Value} {encs : τ → Value}
    {parts : τ → List (Nat × Array Zig.Byte)}
    {decs : ∀ {σ : Type}, (τ → σ) → Value → Array Zig.Byte → Zig.Result σ} {ofSum : τ → σ}
    {tagInj : T → Value} {te : Zig.Enc T} {tagOf : σ → T} {arms : Zig.Enc.Arms σ T}
    (_ : f.types[t]? = some (.union name layout (some tag) fields)) (_ : unionAlts? f t = some alts)
    (_ : unionTy f t = true) (_ : unionOffsets? f t = some (to, po)) (_ : layoutOf f t = some (size, align))
    (_ : Stored f (n + 1) tag tagInj te) (hs : ∃ ds, StoredAlts f (n + 1) po alts encs parts decs ds)
    (_ : ∀ x, enc (ofSum x) = encs x) (_ : ∀ v, (enc v).hasCount 2 = true → ∃ x, ofSum x = v)
    (_ : ∀ x, tagInj (tagOf (ofSum x)) = (encs x).first) (_ : ∀ x, arms.parts (ofSum x) = parts x)
    (hdec : ∀ g bs, arms.decode g bs = decs ofSum (tagInj g) bs) (bs : Array Zig.Byte) (v : σ)
    (hv : ((Zig.Enc.tagged size align to te tagOf arms).decode bs).run = some (.ok v)) : ∃ x, ofSum x = v := by
  obtain ⟨ds, hs⟩ := hs
  rw [Zig.Enc.tagged_decode, ExceptT.run_bind] at hv
  cases ht : (@Zig.Enc.decodeAt _ te bs to).run with
  | none => rw [ht] at hv; cases hv
  | some g =>
    rw [ht] at hv
    cases g with
    | error _ => cases hv
    | ok g => exact hs.range ofSum (tagInj g) bs v (by rw [← hdec]; exact hv)

end Air2Lean.Sem
