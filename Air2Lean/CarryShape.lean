import Air2Lean.SemCarried
import Air2Lean.SemRoundTrip
import ZigLean.ByteViews

/-!
# The types whose values are their bytes (V02)

`Sem.carryProgram` gives an instruction the bytes of a value in place of the value. `Shape` describes the
types for which the two are the same where the value exists: an integer, a `bool`, an enum, and an array, a
struct or a tuple of these. For such a type (`Shape.good`):

* a value of the type has bytes of the type's size, which decode to it (`Sem.RoundTrips`);
* what a decode gives is a value of the type;
* a copy, part by part, of bytes that a load decodes has the bytes of the loaded value.

`shapeOf` reads the shape off a function's type table. It is decided by evaluation, and two types of two
functions with one shape have one dictionary, so a call can be compared across type tables.

Not in the class, with the law that fails:

* a float: a NaN's bytes are undefined, so they decode to no value (`Sem.floatEncAt_nan`);
* a pointer: a load of a value that is `.unspecified` reads all its pointer bytes as addresses at once
  (`Zig.decodeLoad`), a copy each part's own;
* an optional, an error union, a union, a vector and a `packed` struct: no law here yet.
-/

namespace Air2Lean.Sem

open Zig

/-- The value type `T` of an AIR type, with what its memory dictionary depends on. `nil` and `cons` are the
fields of a `fields`, in one inductive type so that equality is derived. -/
inductive Shape where
  /-- `uN`/`iN` at a byte order; `ext`: padding bits are stored extended; `cap`: the alignment cap. -/
  | int (order : ByteOrder) (ext : Bool) (cap : Option Nat) (signed : Bool) (w : Nat)
  /-- `bool`; `ext`: stored as a whole byte. -/
  | bool (ext : Bool)
  | enum (order : ByteOrder) (ext : Bool) (cap : Option Nat) (signed : Bool) (w : Nat) (exhaustive : Bool)
      (names : Array (String × Int))
  | items (n : Nat) (item : Shape)
  | fields (size align : Nat) (parts : Shape)
  | nil
  | cons (off : Nat) (part rest : Shape)
  deriving DecidableEq, Repr

namespace Shape

/-- The dictionary of an integer (`Sem.intEnc`). -/
@[instance_reducible] def intDict (o : ByteOrder) (ext : Bool) (cap : Option Nat) (s : Bool) (w : Nat) : Zig.Enc (BitVec w) :=
  if ext then intEncExt o s w cap else intEncOf o w cap

/-- The dictionary of a `bool` (`Sem.boolEnc`). -/
@[instance_reducible] def boolDict (ext : Bool) : Zig.Enc Bool := if ext then inferInstance else boolEncLoose

def size : Shape → Nat
  | .int _ _ c _ w | .enum _ _ c _ w _ _ => intSizeAt c w
  | .bool _ => 1
  | .items n s => n * s.size
  | .fields size _ _ => size
  | .nil | .cons .. => 0

mutual

/-- The memory dictionary of the type (`Sem.encOf`). -/
@[instance_reducible] def enc : Shape → Zig.Enc Value
  | .int o x c s w => encVia (intDict o x c s w) (.int s w) (intLane w)
  | .bool x => encVia (boolDict x) .bool boolLane
  | .enum o x c s w ex names => enumEnc s w (intDict o x c s w) ex names
  | .items n s => arrayEnc n s.enc
  | .fields size align ps => structEnc size align ps.parts
  | .nil | .cons .. => encVia (inferInstance : Zig.Enc Unit) (fun _ => .void) fun _ => none

/-- The offset and the dictionary of each field. -/
def parts : Shape → List (Nat × Zig.Enc Value)
  | .cons o s r => (o, s.enc) :: r.parts
  | _ => []

end

mutual

/-- Is `v` a value of the type (`Sem.valOkIn`)? -/
def ok : Shape → Value → Bool
  | .int _ _ _ s w, .int s' w' _ => s == s' && w == w'
  | .bool _, .bool _ => true
  | .enum _ _ _ s w ex names, v@(.int s' w' _) => (s == s' && w == w') && (!ex || v.named names)
  | .items n s, v => v.hasCount n && (v.items?.getD []).all s.ok
  | .fields _ _ ps, v => v.items?.any ps.okParts
  | _, _ => false

/-- Are these the values of the fields? -/
def okParts : Shape → List Value → Bool
  | .nil, [] => true
  | .cons _ s r, v :: vs => s.ok v && r.okParts vs
  | _, _ => false

end

mutual

/-- The copy of a value part by part (`Sem.copyOf`). -/
def copy : Shape → Zig.Bytes.Copy
  | .items n s => Zig.Bytes.Copy.items n s.size s.copy
  | .fields size _ ps => Zig.Bytes.Copy.fields size ps.copies
  | s => @Zig.Bytes.Copy.leaf Value s.enc

/-- The offset, the size and the copy of each field. -/
def copies : Shape → List (Nat × Nat × Zig.Bytes.Copy)
  | .cons o s r => (o, s.size, s.copy) :: r.copies
  | _ => []

end

/-- The byte ranges of the fields. -/
def ranges : Shape → List (Nat × Nat)
  | .cons o s r => (o, s.size) :: r.ranges
  | _ => []

mutual

/-- A cap that a target can have, and fields that fit and do not overlap. -/
def wf : Shape → Bool
  | .int _ _ c _ _ | .enum _ _ c _ _ _ _ => capValid c
  | .bool _ => true
  | .items _ s => s.wf
  | .fields size _ ps => ps.wfParts && LayoutOk size ps.ranges
  | .nil | .cons .. => false

def wfParts : Shape → Bool
  | .nil => true
  | .cons _ s r => s.wf && r.wfParts
  | _ => false

end

end Shape

/-! ## Bytes read as addresses

A decode that is not `.unspecified` is the decode of the bytes with their pointer bytes read as addresses. -/

/-- One byte of `Zig.exposeBytes`. -/
def exposeByte (blocks : Array Block) : Byte → Byte
  | .ptrFrag q i =>
    match addrIn blocks q with
    | some a => .int (BitVec.ofNat 8 ((BitVec.ofInt 64 a).toNat >>> (8 * i.val)))
    | none => .ptrFrag q i
  | b => b

theorem exposeBytes_eq (blocks : Array Block) (bs : Array Byte) :
    exposeBytes blocks bs = bs.map (exposeByte blocks) := by
  unfold exposeBytes
  congr 1

theorem exposeBytes_extract (blocks : Array Block) (bs : Array Byte) (a b : Nat) :
    (exposeBytes blocks bs).extract a b = exposeBytes blocks (bs.extract a b) := by
  simp only [exposeBytes_eq, Array.map_extract]

/-- A decode of `e` is `.unspecified`, or the same after `Zig.exposeBytes`. -/
def Exposed {α : Type} (e : Zig.Enc α) : Prop :=
  ∀ blocks bs, e.decode bs = throw .unspecified ∨ e.decode bs = e.decode (exposeBytes blocks bs)

theorem throw_ne_pure {α : Type} {e : Zig.Error} {a : α} (h : (throw e : Result α) = pure a) : False := by
  have := congrArg (fun r : Result α => r.run) h
  cases this

theorem Result.pure_inj {α : Type} {a b : α} (h : (pure a : Result α) = pure b) : a = b := by
  have := congrArg (fun r : Result α => r.run) h
  cases this
  rfl

theorem decodeLoad_exposed {α : Type} {e : Zig.Enc α} (h : Exposed e) {blocks : Array Block} {bs : Array Byte} {a : α}
    (hd : e.decode bs = pure a ∨ e.decode (exposeBytes blocks bs) = pure a) :
    @decodeLoad α e blocks bs = pure a := by
  rcases h blocks bs with hu | he
  · rcases hd with hd | hd
    · exact (throw_ne_pure (hu.symm.trans hd)).elim
    · have hf : bs.any Byte.isPtrFrag = true := by
        by_cases hf : bs.any Byte.isPtrFrag = true
        · exact hf
        · exfalso
          have : exposeBytes blocks bs = bs := by
            rw [exposeBytes_eq]
            apply Array.ext
            · simp
            · intro i h1 h2
              have hb : bs[i].isPtrFrag = false := by
                simp only [Array.any_eq_true, not_exists, Bool.not_eq_true] at hf
                exact hf i h2
              rw [Array.getElem_map]
              cases hx : bs[i] <;> first | rfl | (rw [hx] at hb; cases hb)
          rw [this] at hd
          exact throw_ne_pure (hu.symm.trans hd)
      unfold decodeLoad
      rw [hu, hd]
      simp only [hf, ↓reduceIte]
      rfl
  · have : e.decode bs = pure a := by
      rcases hd with hd | hd
      · exact hd
      · rw [he, hd]
    exact decodeLoad_of_decode this

theorem Exposed.map {α β : Type} {x y : Result α} (g : α → β) (h : x = throw .unspecified ∨ x = y) :
    g <$> x = throw .unspecified ∨ g <$> x = g <$> y := by
  rcases h with h | h
  · left; rw [h]; rfl
  · right; rw [h]

theorem Exposed.bind {α β : Type} {x y : Result α} (g : α → Result β) (h : x = throw .unspecified ∨ x = y) :
    x >>= g = throw .unspecified ∨ x >>= g = y >>= g := by
  rcases h with h | h
  · left; rw [h]; rfl
  · right; rw [h]

/-- One step of `Zig.intOfBytes`. -/
private def intStep (n : Nat) (trunc : Bool) : Byte × Nat → Result (BitVec n) → Result (BitVec n) :=
  fun (b, i) acc => do
    let hi ← acc
    match byteBits n i trunc b with
    | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
    | none => throw .unspecified

private theorem intFold_exposed (blocks : Array Block) (n : Nat) (trunc : Bool) : ∀ l : List (Byte × Nat),
    l.foldr (intStep n trunc) (pure 0) = throw .unspecified ∨
      ∃ x, l.foldr (intStep n trunc) (pure 0) = pure x ∧
        (l.map fun (b, i) => (exposeByte blocks b, i)).foldr (intStep n trunc) (pure 0) = pure x
  | [] => .inr ⟨0, rfl, rfl⟩
  | (b, i) :: l => by
    rcases intFold_exposed blocks n trunc l with h | ⟨x, h, h'⟩
    · left; rw [List.foldr_cons, h]; rfl
    · simp only [List.map_cons, List.foldr_cons, h, h']
      simp only [intStep, pure_bind]
      cases b with
      | ptrFrag q j => left; rfl
      | _ =>
        simp only [exposeByte]
        split
        · exact .inr ⟨_, rfl, rfl⟩
        · exact .inl rfl

theorem intOfBytes_exposed (blocks : Array Block) (n : Nat) (trunc : Bool) (bs : Array Byte) :
    intOfBytes n bs trunc = throw .unspecified ∨
      intOfBytes n bs trunc = intOfBytes n (bs.map (exposeByte blocks)) trunc := by
  have e : ∀ bs : Array Byte, intOfBytes n bs trunc =
      (bs.toList.take ((n + 7) / 8)).zipIdx.foldr (intStep n trunc) (pure 0) := fun bs => by
    unfold intOfBytes
    rw [← Array.foldr_toList]
    simp only [Array.toList_zipIdx, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    rfl
  rw [e, e]
  rcases intFold_exposed blocks n trunc (bs.toList.take ((n + 7) / 8)).zipIdx with h | ⟨x, h, h'⟩
  · exact .inl h
  · right
    rw [h, ← h', Array.toList_map, ← List.map_take, List.zipIdx_map]
    rfl

theorem intOfBytesOf_exposed (o : ByteOrder) (blocks : Array Block) (n : Nat) (trunc : Bool) (bs : Array Byte) :
    intOfBytesOf o n bs trunc = throw .unspecified ∨
      intOfBytesOf o n bs trunc = intOfBytesOf o n (exposeBytes blocks bs) trunc := by
  rw [exposeBytes_eq]
  cases o with
  | little => exact intOfBytes_exposed blocks n trunc bs
  | big =>
    have h := intOfBytes_exposed blocks n trunc (bs.extract 0 ((n + 7) / 8)).reverse
    rw [Array.map_reverse, Array.map_extract] at h
    exact h

theorem Exposed.intDict (o : ByteOrder) (ext : Bool) (cap : Option Nat) (s : Bool) (w : Nat) :
    Exposed (Shape.intDict o ext cap s w) := by
  intro blocks bs
  unfold Shape.intDict
  cases ext with
  | false => exact intOfBytesOf_exposed o blocks w false bs
  | true => exact Exposed.bind _ (intOfBytesOf_exposed o blocks (8 * intSizeAt cap w) false bs)

theorem Exposed.boolDict (ext : Bool) : Exposed (Shape.boolDict ext) := by
  intro blocks bs
  have hb : (exposeBytes blocks bs)[0]? = (bs[0]?).map (exposeByte blocks) := by
    rw [exposeBytes_eq, Array.getElem?_map]
  have he : ∃ g : Option Byte → Result Bool, (∀ bs, (Shape.boolDict ext).decode bs = g bs[0]?) ∧ g none = throw .unspecified ∧
      ∀ q i, g (some (.ptrFrag q i)) = throw .unspecified := by
    cases ext
    · exact ⟨fun b => match b with
        | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
        | some (.mask d x) =>
          if d ≠ 1 then throw .unspecified
          else if x = 0 then pure false else if x = 1 then pure true else throw .illegal
        | _ => throw .unspecified, fun _ => rfl, rfl, fun _ _ => rfl⟩
    · exact ⟨fun b => match b with
        | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
        | _ => throw .unspecified, fun _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨g, he, hn, hp⟩ := he
  rw [he, he, hb]
  rcases bs[0]? with _ | b
  · exact .inl hn
  · cases b with
    | ptrFrag q i => exact .inl (hp q i)
    | _ => exact .inr rfl

/-! ## The laws of a type -/

/-- The values `ok` of a type with the dictionary `d` and the copy `c`: their bytes decode to them, a decode
gives one of them, and a copy of the bytes of one that a load gives has its bytes. -/
structure CopyOk (ok : Value → Bool) (d : Zig.Enc Value) (c : Zig.Bytes.Copy) : Prop where
  rt : ∀ {v}, ok v = true → RoundTrips d v
  typed : ∀ {bs v}, d.decode bs = pure v → ok v = true
  copy : ∀ {blocks bs v}, d.decode bs = pure v ∨ d.decode (exposeBytes blocks bs) = pure v →
    c blocks bs = pure (d.encode v)

/-- A load gives a value of the type, and a copy gives its bytes. -/
theorem CopyOk.load {ok : Value → Bool} {d : Zig.Enc Value} {c : Zig.Bytes.Copy} (h : CopyOk ok d c)
    {blocks : Array Block} {bs : Array Byte} {v : Value} (hd : @decodeLoad Value d blocks bs = pure v) :
    ok v = true ∧ c blocks bs = pure (d.encode v) := by
  have hd : d.decode bs = pure v ∨ d.decode (exposeBytes blocks bs) = pure v := by
    rcases @decodeLoad_ok Value d _ _ _ (by rw [hd]; rfl) with h | ⟨-, h⟩
    · exact .inl (Result.eq_pure_of_run h)
    · exact .inr (Result.eq_pure_of_run h)
  exact ⟨hd.elim h.typed h.typed, h.copy hd⟩

/-- A type that is copied as one value. -/
theorem CopyOk.leaf {ok : Value → Bool} {d : Zig.Enc Value} (rt : ∀ {v}, ok v = true → RoundTrips d v)
    (typed : ∀ {bs v}, d.decode bs = pure v → ok v = true) (h : Exposed d) :
    CopyOk ok d (@Zig.Bytes.Copy.leaf Value d) where
  rt := rt
  typed := typed
  copy {blocks bs v} hd := by
    unfold Zig.Bytes.Copy.leaf
    rw [decodeLoad_exposed h hd]
    rfl

theorem map_eq_pure {α β : Type} {g : α → β} {x : Result α} {b : β} (h : g <$> x = pure b) :
    ∃ a, x = pure a ∧ g a = b := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, ha, h⟩ := result_bind_eq_pure h
  exact ⟨a, ha, Result.pure_inj h⟩

theorem intDict_lawful {o : ByteOrder} {ext : Bool} {cap : Option Nat} (h : capValid cap = true) (s : Bool) (w : Nat) :
    @LawfulEnc _ (Shape.intDict o ext cap s w) := by
  unfold Shape.intDict
  cases ext
  · exact intEncOf_lawful o w cap
  · exact intEncExt_lawful o s w cap h

theorem boolDict_lawful (ext : Bool) : @LawfulEnc _ (Shape.boolDict ext) := by
  cases ext
  · exact boolEncLoose_lawful
  · exact inferInstanceAs (LawfulEnc Bool)

theorem CopyOk.int {o : ByteOrder} {ext : Bool} {cap : Option Nat} (h : capValid cap = true) (s : Bool) (w : Nat) :
    CopyOk (Shape.int o ext cap s w).ok (Shape.int o ext cap s w).enc (Shape.int o ext cap s w).copy := by
  refine .leaf (fun {v} hv => ?_) (fun {bs v} hd => ?_) fun blocks bs => ?_
  · cases v <;> simp only [Shape.ok, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    show RoundTrips (encVia _ (.int _ _) (intLane _)) _
    exact .via (by simp [intLane]) (readsBack_of_lawful (intDict_lawful h _ _) _)
  · obtain ⟨x, -, rfl⟩ := map_eq_pure (g := Value.int s w) hd
    simp [Shape.ok]
  · exact Exposed.map (Value.int s w) (Exposed.intDict o ext cap s w blocks bs)

theorem CopyOk.bool (ext : Bool) : CopyOk (Shape.bool ext).ok (Shape.bool ext).enc (Shape.bool ext).copy := by
  refine .leaf (fun {v} hv => ?_) (fun {bs v} hd => ?_) fun blocks bs => ?_
  · cases v <;> simp only [Shape.ok, Bool.false_eq_true] at hv
    show RoundTrips (encVia _ .bool boolLane) _
    exact .via rfl (readsBack_of_lawful (boolDict_lawful _) _)
  · obtain ⟨x, -, rfl⟩ := map_eq_pure (g := Value.bool) hd
    simp [Shape.ok]
  · exact Exposed.map Value.bool (Exposed.boolDict ext blocks bs)

theorem CopyOk.enum {o : ByteOrder} {ext : Bool} {cap : Option Nat} (h : capValid cap = true) (s : Bool) (w : Nat)
    (ex : Bool) (names : Array (String × Int)) : CopyOk (Shape.enum o ext cap s w ex names).ok
      (Shape.enum o ext cap s w ex names).enc (Shape.enum o ext cap s w ex names).copy := by
  refine .leaf (fun {v} hv => ?_) (fun {bs v} hd => ?_) fun blocks bs => ?_
  · cases v <;> simp only [Shape.ok, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨rfl, rfl⟩, hn⟩ := hv
    exact enumEnc_roundTrips (intDict_lawful h _ _) hn
  · obtain ⟨x, -, hd⟩ := result_bind_eq_pure (f := fun x =>
      if !ex || (Value.int s w x).named names then pure (Value.int s w x) else throw .illegal) hd
    split at hd
    · next hn =>
      obtain rfl := Result.pure_inj hd
      simpa [Shape.ok] using hn
    · exact (throw_ne_pure hd).elim
  · exact Exposed.bind (fun x =>
      if !ex || (Value.int s w x).named names then pure (Value.int s w x) else throw .illegal) (Exposed.intDict o ext cap s w blocks bs)

/-! ## Arrays -/

theorem encVia_encode {α : Type} {e : Zig.Enc α} {inj : α → Value} {proj : Value → Option α} {a : α}
    (h : proj (inj a) = some a) : (encVia e inj proj).encode (inj a) = e.encode a := by
  show (match proj (inj a) with | some a => e.encode a | none => _) = _
  rw [h]

theorem arrayEnc_encode {n : Nat} {d : Zig.Enc Value} (x : Vector Value n) :
    (arrayEnc n d).encode (.ofList x.toList) = (x.toArray.map d.encode).flatten :=
  encVia_encode (e := Zig.Enc.vectorWith n d) (inj := fun v => Value.ofList v.toList) (a := x)
    (by simp only [Value.items?_ofList, Vector.length_toList, ↓reduceDIte]; rfl)

theorem CopyOk.items {ok : Value → Bool} {d : Zig.Enc Value} {c : Zig.Bytes.Copy} (h : CopyOk ok d c) (n : Nat) :
    CopyOk (fun v => v.hasCount n && (v.items?.getD []).all ok) (arrayEnc n d) (Zig.Bytes.Copy.items n d.size c) where
  rt {v} hv := by
    simp only [Value.hasCount, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨vs, hi, hn⟩ := Option.map_eq_some_iff.1 hv.1
    rw [hi] at hv
    exact arrayEnc_roundTrips hi hn fun x hx => h.rt (List.all_eq_true.1 hv.2 x hx)
  typed {bs v} hd := by
    obtain ⟨x, hx, rfl⟩ := map_eq_pure hd
    have hi := (@vector_decode_iff Value d n bs x).1 hx
    simp only [Value.hasCount, Value.items?_ofList, Option.map_some, Vector.length_toList, beq_self_eq_true,
      Bool.true_and, Option.getD_some, List.all_eq_true]
    intro v hv
    obtain ⟨i, hn, rfl⟩ := List.mem_iff_getElem.1 hv
    have hn : i < n := by simpa using hn
    simpa using h.typed (hi i hn)
  copy {blocks bs v} hd := by
    have : ∃ x : Vector Value n, v = .ofList x.toList ∧ ∀ i (hi : i < n),
        c blocks (bs.extract (i * d.size) (i * d.size + d.size)) = pure (d.encode x[i]) := by
      rcases hd with hd | hd
      · obtain ⟨x, hx, rfl⟩ := map_eq_pure hd
        exact ⟨x, rfl, fun i hi => h.copy (.inl ((@vector_decode_iff Value d n bs x).1 hx i hi))⟩
      · obtain ⟨x, hx, rfl⟩ := map_eq_pure hd
        refine ⟨x, rfl, fun i hi => h.copy (.inr ?_)⟩
        rw [← exposeBytes_extract]
        exact (@vector_decode_iff Value d n _ x).1 hx i hi
    obtain ⟨x, rfl, hc⟩ := this
    rw [arrayEnc_encode]
    unfold Zig.Bytes.Copy.items
    have hm : (Array.range n).mapM (fun i => c blocks (bs.extract (i * d.size) (i * d.size + d.size))) =
        pure (x.toArray.map d.encode) := by
      rw [Array.mapM_eq_mapM_toList, list_mapM_pure_of (g := fun i => d.encode (x.toArray[i]?.getD .void))]
      · rw [map_pure]
        congr 1
        apply Array.ext
        · simp
        · intro i h1 h2
          have hi : i < n := by simpa using h2
          simp [hi]
      · intro i hi
        have hi : i < n := by simpa using hi
        rw [hc i hi]
        simp [hi]
    show ((Array.range n).mapM _ >>= fun xs => pure xs.flatten) = _
    rw [hm]
    rfl

/-! ## Structs and tuples -/

/-- The laws of the fields `ps`, each at its offset. -/
structure PartsOk (ps : Shape) : Prop where
  rt : ∀ {vs}, ps.okParts vs = true → ps.parts.length = vs.length ∧ ∀ x ∈ ps.parts.zip vs, RoundTrips x.1.2 x.2
  typed : ∀ {bs vs}, (ps.parts.mapM fun part => (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) = pure vs →
    ps.okParts vs = true
  copy : ∀ {blocks bs vs}, (ps.parts.mapM fun part => (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) = pure vs ∨
      (ps.parts.mapM fun part => (@Zig.Enc.decodeAt Value part.2 (exposeBytes blocks bs) part.1 : Result Value)) = pure vs →
    ∀ acc : Array Byte, (ps.copies.foldlM (init := acc) fun acc (off, n, c) => do
        pure (writeBytes acc off (← c blocks (bs.extract off (off + n)))) : Result (Array Byte)) =
      pure ((encodedParts ps.parts vs).foldl (fun acc (o, bs) => writeBytes acc o bs) acc)
  ranges : ps.ranges = partRanges ps.parts

/-- A shape's laws. -/
def Shape.Good (s : Shape) : Prop := CopyOk s.ok s.enc s.copy ∧ s.size = s.enc.size

theorem PartsOk.nil : PartsOk .nil where
  rt {vs} h := by
    cases vs with
    | nil => exact ⟨rfl, fun x hx => by simp [Shape.parts] at hx⟩
    | cons v vs => simp [Shape.okParts] at h
  typed {bs vs} h := by
    simp only [Shape.parts, List.mapM_nil] at h
    obtain rfl := Result.pure_inj h
    rfl
  copy {blocks bs vs} h acc := by
    simp only [Shape.parts, List.mapM_nil, or_self] at h
    obtain rfl := Result.pure_inj h
    rfl
  ranges := rfl

theorem PartsOk.cons {o : Nat} {s r : Shape} (hs : s.Good) (hr : PartsOk r) : PartsOk (.cons o s r) where
  rt {vs} h := by
    cases vs with
    | nil => simp [Shape.okParts] at h
    | cons v vs =>
      simp only [Shape.okParts, Bool.and_eq_true] at h
      obtain ⟨hl, hx⟩ := hr.rt h.2
      simp only [Shape.parts, List.length_cons, hl, List.zip_cons_cons, List.mem_cons, true_and]
      rintro x (rfl | hx')
      · exact hs.1.rt h.1
      · exact hx x hx'
  typed {bs vs} h := by
    simp only [Shape.parts, List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := result_bind_eq_pure h
    obtain ⟨ws, hw, h⟩ := result_bind_eq_pure h
    obtain rfl := Result.pure_inj h
    simp only [Shape.okParts, hr.typed hw, Bool.and_true]
    exact hs.1.typed hv
  copy {blocks bs vs} h acc := by
    simp only [Shape.parts, List.mapM_cons] at h
    have : ∃ v ws, vs = v :: ws ∧ s.copy blocks (bs.extract o (o + s.enc.size)) = pure (s.enc.encode v) ∧
        ((r.parts.mapM fun part => (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) = pure ws ∨
        (r.parts.mapM fun part => (@Zig.Enc.decodeAt Value part.2 (exposeBytes blocks bs) part.1 : Result Value)) =
          pure ws) := by
      rcases h with h | h
      · obtain ⟨v, hv, h⟩ := result_bind_eq_pure h
        obtain ⟨ws, hw, h⟩ := result_bind_eq_pure h
        exact ⟨v, ws, (Result.pure_inj h).symm, hs.1.copy (.inl hv), .inl hw⟩
      · obtain ⟨v, hv, h⟩ := result_bind_eq_pure h
        obtain ⟨ws, hw, h⟩ := result_bind_eq_pure h
        refine ⟨v, ws, (Result.pure_inj h).symm, hs.1.copy (.inr ?_), .inr hw⟩
        rw [← exposeBytes_extract]
        exact hv
    obtain ⟨v, ws, rfl, hc, hw⟩ := this
    simp only [Shape.copies, List.foldlM_cons, hs.2, hc, pure_bind, hr.copy hw]
    rfl
  ranges := by
    simp only [Shape.ranges, Shape.parts, partRanges, List.map_cons, hs.2, hr.ranges]

theorem structDecode {size align : Nat} {ps : List (Nat × Zig.Enc Value)} {bs : Array Byte} {v : Value}
    (h : (structEnc size align ps).decode bs = pure v) :
    ∃ vs, (ps.mapM fun part => (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) = pure vs ∧
      (pure (Value.ofList vs) : Result Value) = pure v :=
  result_bind_eq_pure h

theorem CopyOk.fields {ps : Shape} (h : PartsOk ps) {size align : Nat} (hl : LayoutOk size ps.ranges = true) :
    CopyOk (Shape.fields size align ps).ok (Shape.fields size align ps).enc (Shape.fields size align ps).copy where
  rt {v} hv := by
    simp only [Shape.ok] at hv
    obtain ⟨vs, hi, hv⟩ := (Option.any_eq_true _ _).1 hv
    obtain ⟨hn, hx⟩ := h.rt hv
    exact structEnc_roundTrips hi hn hx (h.ranges ▸ hl)
  typed {bs v} hd := by
    obtain ⟨vs, hv, hd⟩ := structDecode hd
    obtain rfl := Result.pure_inj hd
    simp only [Shape.ok, Value.items?_ofList, Option.any_some]
    exact h.typed hv
  copy {blocks bs v} hd := by
    have : ∃ vs, v = .ofList vs ∧ ((ps.parts.mapM fun part =>
        (@Zig.Enc.decodeAt Value part.2 bs part.1 : Result Value)) = pure vs ∨ (ps.parts.mapM fun part =>
        (@Zig.Enc.decodeAt Value part.2 (exposeBytes blocks bs) part.1 : Result Value)) = pure vs) := by
      rcases hd with hd | hd
      · obtain ⟨vs, hv, hd⟩ := structDecode hd
        exact ⟨vs, (Result.pure_inj hd).symm, .inl hv⟩
      · obtain ⟨vs, hv, hd⟩ := structDecode hd
        exact ⟨vs, (Result.pure_inj hd).symm, .inr hv⟩
    obtain ⟨vs, rfl, hv⟩ := this
    have he : (structEnc size align ps.parts).encode (.ofList vs) = Zig.Enc.fields size (encodedParts ps.parts vs) := by
      show (match (Value.ofList vs).items? with | some vs => Zig.Enc.fields size _ | none => _) = _
      rw [Value.items?_ofList]
      rfl
    show Zig.Bytes.Copy.fields size ps.copies blocks bs = pure ((structEnc size align ps.parts).encode (.ofList vs))
    rw [he]
    exact h.copy hv _

/-- **The laws of a shape**: its values are their bytes. -/
theorem Shape.good_both (s : Shape) : (s.wf = true → s.Good) ∧ (s.wfParts = true → PartsOk s) := by
  induction s with
  | int o x c s w => exact ⟨fun h => ⟨.int h s w, by cases x <;> rfl⟩, fun h => by simp [wfParts] at h⟩
  | bool x => exact ⟨fun _ => ⟨.bool x, by cases x <;> rfl⟩, fun h => by simp [wfParts] at h⟩
  | enum o x c s w ex names => exact ⟨fun h => ⟨.enum h s w ex names, by cases x <;> rfl⟩, fun h => by simp [wfParts] at h⟩
  | items n s ih =>
    refine ⟨fun h => ?_, fun h => by simp [wfParts] at h⟩
    obtain ⟨hc, hz⟩ := ih.1 (by simpa only [wf] using h)
    refine ⟨?_, ?_⟩
    · have := hc.items n
      rw [← hz] at this
      exact this
    · simp only [size, hz]
      rfl
  | fields size align ps ih =>
    refine ⟨fun h => ?_, fun h => by simp [wfParts] at h⟩
    simp only [wf, Bool.and_eq_true] at h
    exact ⟨.fields (ih.2 h.1) h.2, rfl⟩
  | nil => exact ⟨fun h => by simp [wf] at h, fun _ => .nil⟩
  | cons o s r ihs ihr =>
    refine ⟨fun h => by simp [wf] at h, fun h => ?_⟩
    simp only [wfParts, Bool.and_eq_true] at h
    exact .cons (ihs.1 h.1) (ihr.2 h.2)

theorem Shape.good {s : Shape} (h : s.wf = true) : s.Good := s.good_both.1 h

/-! ## Reads of a part -/

namespace Shape

/-- The offset and the shape of the field `k` among the fields. -/
def get : Shape → Nat → Option (Nat × Shape)
  | .cons o s _, 0 => some (o, s)
  | .cons _ _ r, k + 1 => r.get k
  | _, _ => none

/-- The shape of the field `k` of a struct or tuple. -/
def field? : Shape → Nat → Option Shape
  | .fields _ _ ps, k => (ps.get k).map (·.2)
  | _, _ => none

/-- The shape of the items of an array. -/
def item? : Shape → Option Shape
  | .items _ s => some s
  | _ => none

end Shape

theorem Shape.get_wf : ∀ {ps : Shape} {k o : Nat} {s : Shape}, ps.wfParts = true → ps.get k = some (o, s) → s.wf = true
  | .cons _ _ _, 0, _, _, h, hg => by
    simp only [Shape.get, Option.some.injEq, Prod.mk.injEq] at hg
    simp only [Shape.wfParts, Bool.and_eq_true] at h
    exact hg.2 ▸ h.1
  | .cons _ _ _, _ + 1, _, _, h, hg => by
    simp only [Shape.wfParts, Bool.and_eq_true] at h
    exact Shape.get_wf h.2 hg

/-- The field `k` of values of the fields is a value of its shape, and its bytes are at its offset. -/
theorem Shape.get_value {size : Nat} : ∀ {ps : Shape} {k : Nat} {vs : List Value} {v : Value}
    (pre : List (Nat × Array Byte)), ps.wfParts = true → ps.okParts vs = true → vs[k]? = some v →
    LayoutOk size (Zig.partSizes (pre ++ encodedParts ps.parts vs)) = true →
    ∃ o s, ps.get k = some (o, s) ∧ s.ok v = true ∧
      (Zig.Enc.fields size (pre ++ encodedParts ps.parts vs)).extract o (o + s.size) = s.enc.encode v
  | .cons o s r, 0, w :: vs, v, pre, hw, hv, hk, hl => by
    simp only [Shape.wfParts, Bool.and_eq_true] at hw
    simp only [Shape.okParts, Bool.and_eq_true] at hv
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨o, s, rfl, hv.1, ?_⟩
    have hx := Zig.fields_extract (N := size) (o := o) (cs := s.enc.encode w) (pre := pre)
      (post := encodedParts r.parts vs) (by simpa [encodedParts, Shape.parts] using hl)
    rw [(Shape.good hw.1).2, ← ((Shape.good hw.1).1.rt hv.1).size_encode]
    simpa [encodedParts, Shape.parts] using hx
  | .cons o s r, k + 1, w :: vs, v, pre, hw, hv, hk, hl => by
    simp only [Shape.wfParts, Bool.and_eq_true] at hw
    simp only [Shape.okParts, Bool.and_eq_true] at hv
    simp only [List.getElem?_cons_succ] at hk
    have e : pre ++ encodedParts (Shape.cons o s r).parts (w :: vs) =
        (pre ++ [(o, s.enc.encode w)]) ++ encodedParts r.parts vs := by simp [encodedParts, Shape.parts]
    rw [e] at hl ⊢
    exact Shape.get_value _ hw.2 hv.2 hk hl
  | .nil, _, [], _, _, _, _, hk, _ => by simp at hk
  | .nil, _, _ :: _, _, _, _, hv, _, _ => by simp [Shape.okParts] at hv
  | .cons .., _, [], _, _, _, _, hk, _ => by simp at hk
  | .int .., _, _, _, _, hw, _, _, _ | .bool _, _, _, _, _, hw, _, _, _ | .enum .., _, _, _, _, hw, _, _, _
  | .items .., _, _, _, _, hw, _, _, _ | .fields .., _, _, _, _, hw, _, _, _ => by simp [Shape.wfParts] at hw

theorem Value.field_pure : ∀ {k : Nat} {vs : List Value} {v : Value}, (Value.ofList vs).field k = pure v → vs[k]? = some v
  | 0, [], _, h | _ + 1, [], _, h => by cases congrArg (fun r : Result Value => r.run) h
  | 0, _ :: _, _, h => by
    obtain rfl := Result.pure_inj h
    rfl
  | k + 1, _ :: vs, _, h => Value.field_pure (k := k) (vs := vs) h

/-- **A field of a struct or tuple**: the bytes at its place are its value's. -/
theorem Shape.field_value {size align : Nat} {ps : Shape} (hw : (Shape.fields size align ps).wf = true) {v w : Value}
    (hv : (Shape.fields size align ps).ok v = true) {k : Nat} (hf : v.field k = pure w) :
    ∃ o s, ps.get k = some (o, s) ∧ s.ok w = true ∧
      ((Shape.fields size align ps).enc.encode v).extract o (o + s.size) = s.enc.encode w := by
  simp only [Shape.wf, Bool.and_eq_true] at hw
  simp only [Shape.ok] at hv
  obtain ⟨vs, hi, hvs⟩ := (Option.any_eq_true _ _).1 hv
  clear hv
  have hv := hvs
  obtain rfl := ofList_of_items? hi
  have hp := (Shape.good_both ps).2 hw.1
  have hl : LayoutOk size (Zig.partSizes ([] ++ encodedParts ps.parts vs)) = true := by
    rw [List.nil_append, partSizes_encodedParts (hp.rt hv).1 (hp.rt hv).2, ← hp.ranges]
    exact hw.2
  have he : (Shape.fields size align ps).enc.encode (.ofList vs) =
      Zig.Enc.fields size ([] ++ encodedParts ps.parts vs) := by
    show (match (Value.ofList vs).items? with | some vs => Zig.Enc.fields size _ | none => _) = _
    rw [Value.items?_ofList]
    rfl
  rw [he]
  exact Shape.get_value [] hw.1 hv (Value.field_pure hf) hl

/-- **An item of an array**: the bytes at its place are its value's. -/
theorem Shape.item_value {n : Nat} {s : Shape} (hw : s.wf = true) {v w : Value} (hv : (Shape.items n s).ok v = true)
    {k : BitVec 64} (hf : v.item k = pure w) :
    k.toNat < n ∧ s.ok w = true ∧
      ((Shape.items n s).enc.encode v).extract (k.toNat * s.size) (k.toNat * s.size + s.size) = s.enc.encode w := by
  simp only [Shape.ok, Value.hasCount, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨vs, hi, hn⟩ := Option.map_eq_some_iff.1 hv.1
  obtain ⟨-, hv⟩ := hv
  rw [hi, Option.getD_some, List.all_eq_true] at hv
  simp only [Value.item, hi, Zig.index, List.size_toArray, List.getElem_toArray] at hf
  split at hf
  · next hk =>
    obtain rfl := Result.pure_inj hf
    subst hn
    obtain rfl := ofList_of_items? hi
    refine ⟨hk, hv _ (List.getElem_mem hk), ?_⟩
    let x : Vector Value vs.length := ⟨vs.toArray, by simp⟩
    have he : (Shape.items vs.length s).enc.encode (.ofList vs) = (x.toArray.map s.enc.encode).flatten := by
      have := arrayEnc_encode (d := s.enc) x
      simpa [x] using this
    have hs : ∀ a ∈ x.toArray.map s.enc.encode, a.size = s.size := fun a ha => by
      obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 ha
      rw [(Shape.good hw).2]
      exact ((Shape.good hw).1.rt (hv y (by simpa [x] using hy))).size_encode
    have hc := Zig.flatten_chunk (x.toArray.map s.enc.encode) k.toNat hs (by simpa [x] using hk)
    rw [he, show k.toNat * s.size + s.size = (k.toNat + 1) * s.size from (Nat.succ_mul ..).symm, hc]
    simp [x]
  · exact (throw_ne_pure hf).elim

/-! ## The shape of a type of a function -/

/-- The shape `k` of an integer type at the function's dialect (`Sem.intEnc`). -/
def intShape? (f : Func) (w : Nat) (k : ByteOrder → Bool → Option Nat → Shape) : Option Shape :=
  let c := intCap f w
  if w == 8 * intSizeAt c w then some (k (byteOrder f) false c)
  else match f.dialect.intPadding with
    | .extended => some (k (byteOrder f) true c)
    | .loose => some (k (byteOrder f) false c)
    | .unknown => none

/-- The fields at the offsets, each with its shape. -/
def partShapes : List Nat → List (Option Shape) → Option Shape
  | [], [] => some .nil
  | o :: os, some s :: ss => (partShapes os ss).map (.cons o s)
  | _, _ => none

/-- The struct or tuple type `t` with fields of the shapes `ss`. -/
def fieldsShape? (f : Func) (t : TyId) (ss : List (Option Shape)) : Option Shape :=
  match f.layouts[t]? with
  | some l => match l.size, l.align with
    | some size, some align => (partShapes l.offsets.toList ss).map (.fields size align)
    | _, _ => none
  | none => none

/-- The shape of the type `t`, with the exported size; `none` for a type outside the class. The fuel bounds the
nesting. -/
def shapeIn (f : Func) : Nat → TyId → Option Shape
  | 0, _ => none
  | n + 1, t =>
    (match f.types[t]? with
      | some (.int s w) => intShape? f w (.int · · · s w)
      | some .bool => some (.bool (f.dialect.intPadding == Dialect.IntPadding.extended))
      | some (.enum _ tag ex names) => match f.types[tag]? with
        | some (.int s w) => intShape? f w (.enum · · · s w ex names)
        | _ => none
      | some (.array len c sentinel) => (shapeIn f n c).map (.items (len + if sentinel then 1 else 0))
      | some (.struct _ layout fields) =>
        if layout == "packed" then none else fieldsShape? f t (fields.toList.map fun ft : String × TyId => shapeIn f n ft.2)
      | some (.tuple fields) => fieldsShape? f t (fields.toList.map (shapeIn f n))
      | _ => none).filter fun s => byteSize f t == s.size

/-- The shape of the type `t` of `f`: its values are their bytes. -/
def shape? (f : Func) (t : TyId) : Option Shape :=
  if hasDicts f then (shapeIn f.noBody (f.types.size + 1) t).filter Shape.wf else none

theorem intEncAt_eq (f : Func) (w : Nat) (c : Option Nat) : intEncAt f w c = intEncOf (byteOrder f) w c := by
  unfold intEncAt byteOrder
  cases f.dialect.endian <;> cases c <;> rfl

theorem intShape?_eq {f : Func} {w : Nat} {k : ByteOrder → Bool → Option Nat → Shape} {s : Shape}
    (h : intShape? f w k = some s) : ∃ x, s = k (byteOrder f) x (intCap f w) ∧
      ∀ b, intEnc f b w = some (Shape.intDict (byteOrder f) x (intCap f w) b w) := by
  unfold intShape? at h
  unfold intEnc
  simp only [withIntCap_eq, intEncAt_eq]
  dsimp only at h
  split at h
  · next hw =>
    cases h
    exact ⟨false, rfl, fun b => by rw [ite_eq_left hw]; rfl⟩
  · next hw =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    split at h
    · next hp => cases h; exact ⟨true, rfl, fun b => by rw [hp]; rfl⟩
    · next hp => cases h; exact ⟨false, rfl, fun b => by rw [hp]; rfl⟩
    · cases h

theorem boolDict_eq (f : Func) :
    boolEnc f = Shape.boolDict (f.dialect.intPadding == Dialect.IntPadding.extended) := by
  unfold boolEnc withBoolEnc
  cases f.dialect.intPadding <;> rfl

/-- What a shape says of the type `t` of `f` at the fuel `n`. -/
structure ShapedIn (f : Func) (n : Nat) (t : TyId) (s : Shape) : Prop where
  enc : encOf f n t = some s.enc
  ok : ∀ v, valOkIn f n t v = s.ok v
  size : byteSize f t = s.size
  free : sliceFree f n t = true

/-- The fields' dictionaries, values, sizes and copies, from their shapes. -/
theorem partShapes_spec {f : Func} {n : Nat} (ih : ∀ t s, shapeIn f n t = some s → ShapedIn f n t s) :
    ∀ {os : List Nat} {cs : List TyId} {ps : Shape}, partShapes os (cs.map (shapeIn f n)) = some ps →
      os.length = cs.length ∧ (∃ encs, cs.mapM (encOf f n) = some encs ∧ os.zip encs = ps.parts) ∧
      (∀ vs : List Value, ps.okParts vs = (vs.length == cs.length && (cs.zip vs).all fun (c, x) => valOkIn f n c x)) ∧
      cs.all (sliceFree f n) = true ∧
      ∀ k c, cs[k]? = some c → ∃ o s, os[k]? = some o ∧ ps.get k = some (o, s) ∧ shapeIn f n c = some s
  | [], [], _, h => by
    cases h
    exact ⟨rfl, ⟨[], rfl, rfl⟩, fun vs => by cases vs <;> rfl, rfl, fun k c h => by simp at h⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | o :: os, c :: cs, _, h => by
    simp only [List.map_cons] at h
    cases hc : shapeIn f n c with
    | none => rw [hc] at h; cases h
    | some s =>
      rw [hc] at h
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hl, ⟨encs, he, hz⟩, hv, hf, hk⟩ := partShapes_spec ih hp
      have hs := ih c s hc
      refine ⟨by simp [hl], ⟨s.enc :: encs, ?_, ?_⟩, fun vs => ?_, ?_, fun k d hd => ?_⟩
      · rw [List.mapM_cons, hs.enc, he]; rfl
      · simp only [List.zip_cons_cons, hz, Shape.parts]
      · cases vs with
        | nil => rfl
        | cons v vs =>
          simp only [Shape.okParts, hv vs, List.length_cons, List.zip_cons_cons, List.all_cons, hs.ok]
          rw [← Bool.and_assoc, ← Bool.and_assoc, Bool.and_comm (s.ok v)]
          congr 2
          exact Bool.eq_iff_iff.2 (by simp)
      · simp only [List.all_cons, hs.free, hf, Bool.and_self]
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
          subst hd
          exact ⟨o, s, rfl, rfl, hc⟩
        | succ k => exact hk k d hd

theorem fieldsShape?_eq {f : Func} {t : TyId} {ss : List (Option Shape)} {s : Shape} (h : fieldsShape? f t ss = some s) :
    ∃ l size align ps, f.layouts[t]? = some l ∧ l.size = some size ∧ l.align = some align ∧
      partShapes l.offsets.toList ss = some ps ∧ s = .fields size align ps := by
  unfold fieldsShape? at h
  split at h
  · next l hl =>
    split at h
    · next size align hs ha =>
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨l, size, align, ps, hl, hs, ha, hp, rfl⟩
    · cases h
  · cases h

/-- The dictionary and the values of a struct or tuple, from its fields'. -/
theorem fieldsShape_spec {f : Func} {n : Nat} (ih : ∀ t s, shapeIn f n t = some s → ShapedIn f n t s) {t : TyId}
    {cs : List TyId} {s : Shape} (h : fieldsShape? f t (cs.map (shapeIn f n)) = some s) :
    structEncOf f.layouts[t]? cs.length (cs.mapM (encOf f n)) = some s.enc ∧
      (∀ v, s.ok v = (v.hasCount cs.length && (cs.zip (v.items?.getD [])).all fun (c, x) => valOkIn f n c x)) ∧
      cs.all (sliceFree f n) = true := by
  obtain ⟨l, size, align, ps, hl, hs, ha, hp, rfl⟩ := fieldsShape?_eq h
  obtain ⟨hn, ⟨encs, he, hz⟩, hv, hf, -⟩ := partShapes_spec ih hp
  refine ⟨?_, fun v => ?_, hf⟩
  · have hn : l.offsets.size = cs.length := by simpa using hn
    simp only [structEncOf, hl, he, hs, ha, hn, beq_self_eq_true, ↓reduceIte, hz]
    rfl
  · simp only [Shape.ok, Value.hasCount]
    cases v.items? with
    | none => simp
    | some vs => simp only [Option.any_some, hv, Option.map_some, Option.getD_some]; rfl

theorem shapeIn_spec (f : Func) : ∀ n t s, shapeIn f n t = some s → ShapedIn f n t s
  | 0, _, _, h => by cases h
  | n + 1, t, s, h => by
    have ih := shapeIn_spec f n
    unfold shapeIn at h
    obtain ⟨h, hz⟩ := Option.filter_eq_some_iff.1 h
    have hz : byteSize f t = s.size := by simpa using hz
    split at h
    · next sg w ht =>
      obtain ⟨x, rfl, he⟩ := intShape?_eq h
      refine ⟨?_, fun v => ?_, hz, by simp only [sliceFree, ht]⟩
      · simp only [encOf, ht, he, Option.map_some]; rfl
      · cases v <;> simp only [valOkIn, ht, valOk, Shape.ok]
    · next ht =>
      cases h
      refine ⟨?_, fun v => ?_, hz, by simp only [sliceFree, ht]⟩
      · simp only [encOf, ht, boolDict_eq]; rfl
      · cases v <;> simp only [valOkIn, ht, valOk, Shape.ok]
    · next ex names ht =>
      split at h
      · next sg w hg =>
        obtain ⟨x, rfl, he⟩ := intShape?_eq h
        refine ⟨?_, fun v => ?_, hz, by simp only [sliceFree, ht]⟩
        · simp only [encOf, ht, hg, he, Option.map_some]; rfl
        · cases v <;> simp [valOkIn, ht, hg, valOk, Shape.ok]
      · cases h
    · next len c st ht =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have hc := ih c s hs
      refine ⟨?_, fun v => ?_, hz, by simp only [sliceFree, ht, hc.free]⟩
      · simp only [encOf, ht, hc.enc, Option.map_some]; rfl
      · simp only [valOkIn, ht, Shape.ok, funext hc.ok]
    · next layout fields ht =>
      split at h
      · cases h
      · next hp =>
        have h : fieldsShape? f t ((fields.toList.map (·.2)).map (shapeIn f n)) = some s := by
          rw [List.map_map]; exact h
        obtain ⟨he, hv, hf⟩ := fieldsShape_spec ih h
        refine ⟨?_, fun v => ?_, hz, ?_⟩
        · simp only [List.length_map, Array.length_toList, List.mapM_map] at he
          simp only [encOf, ht, hp, Bool.false_eq_true, ↓reduceIte]
          exact he
        · rw [hv]
          simp only [valOkIn, ht, hp, Bool.false_eq_true, ↓reduceIte, List.length_map, Array.length_toList]
          rw [List.zip_map_left, List.all_map]
          rfl
        · simp only [sliceFree, ht]
          rw [← Array.all_toList]
          rw [List.all_map] at hf
          exact hf
    · next fields ht =>
      obtain ⟨he, hv, hf⟩ := fieldsShape_spec ih h
      refine ⟨?_, fun v => ?_, hz, ?_⟩
      · simp only [Array.length_toList] at he
        simp only [encOf, ht]
        exact he
      · rw [hv]
        simp only [valOkIn, ht, Array.length_toList]
      · simp only [sliceFree, ht]
        rw [← Array.all_toList]
        exact hf
    · cases h

theorem partShapes_mono {g g' : TyId → Option Shape} (h : ∀ t s, g t = some s → g' t = some s) :
    ∀ {os : List Nat} {cs : List TyId} {ps : Shape}, partShapes os (cs.map g) = some ps → partShapes os (cs.map g') = some ps
  | [], [], _, hp => hp
  | [], _ :: _, _, hp | _ :: _, [], _, hp => by cases hp
  | o :: os, c :: cs, _, hp => by
    simp only [List.map_cons] at hp ⊢
    cases hc : g c with
    | none => rw [hc] at hp; cases hp
    | some s =>
      rw [hc] at hp
      obtain ⟨ps, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
      rw [h c s hc]
      simp only [partShapes, partShapes_mono h hq, Option.map_some]

theorem fieldsShape?_mono {f : Func} {t : TyId} {g g' : TyId → Option Shape} (h : ∀ t s, g t = some s → g' t = some s)
    {cs : List TyId} {s : Shape} (hs : fieldsShape? f t (cs.map g) = some s) : fieldsShape? f t (cs.map g') = some s := by
  obtain ⟨l, size, align, ps, hl, hz, ha, hp, rfl⟩ := fieldsShape?_eq hs
  simp only [fieldsShape?, hl, hz, ha, partShapes_mono h hp, Option.map_some]

/-- More fuel finds the same shape. -/
theorem shapeIn_succ (f : Func) : ∀ n t s, shapeIn f n t = some s → shapeIn f (n + 1) t = some s
  | 0, _, _, h => by cases h
  | n + 1, t, s, h => by
    have ih := shapeIn_succ f n
    unfold shapeIn at h ⊢
    obtain ⟨h, hz⟩ := Option.filter_eq_some_iff.1 h
    refine Option.filter_eq_some_iff.2 ⟨?_, hz⟩
    split at h
    · exact h
    · exact h
    · exact h
    · next c st ht =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [ih _ s hs, Option.map_some]
    · next fields ht =>
      split at h
      · cases h
      · next hp =>
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h : fieldsShape? f t ((fields.toList.map (·.2)).map (shapeIn f n)) = some s := by
          rw [List.map_map]; exact h
        have := fieldsShape?_mono ih h
        rw [List.map_map] at this
        exact this
    · exact fieldsShape?_mono ih h
    · cases h

theorem shapeIn_mono {f : Func} {n m : Nat} (h : n ≤ m) {t : TyId} {s : Shape} (hs : shapeIn f n t = some s) :
    shapeIn f m t = some s := by
  induction h with
  | refl => exact hs
  | step _ ih => exact shapeIn_succ f _ t s ih

end Air2Lean.Sem
