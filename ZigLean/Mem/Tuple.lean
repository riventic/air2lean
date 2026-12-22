module

public import ZigLean.Mem.Enc

/-!
# The storage dictionary of a tuple

A tuple `struct { A, B, C }` is the right-nested `A × B × C` (`Air2Lean/Emit.lean`'s `emitTy`) at
the exporter's field offsets (in declaration order: the tuple rule, `Air2Lean/Check.lean`'s
`tupleLayoutError?`). Its dictionary is built from the last field to the first:
`tupleCons o₀ a (tupleCons o₁ b (tupleLast size align o₂ c))`. Each level spans all `size` bytes
of the tuple: its fields at their offsets in the whole tuple, every other byte (padding, the fields
of the levels around it) undefined. The field ranges are disjoint (the tuple rule, and
`checkFieldRanges`), so a level writes its field over undefined bytes.

The translator binds it (`emitStorageEnc`) at every memory access of a tuple, at every Zig
version: a load, a store, a field of a struct, union payload, array item or optional payload in
memory, and a Zig ≤0.16 representation `@bitCast` of an array of tuples. The dictionary is lawful by `ZigLean/Mem/TupleLaws.lean` (`docs/aggregate-casts.md` §Tuples in
memory).
-/

@[expose] public section

namespace Zig

/-- The last field of a tuple of `size` bytes and alignment `align`: `enc`'s value at offset
`off`, the other bytes undefined. A one-field tuple is this alone (its Lean type is the field's). -/
@[instance_reducible] def Enc.tupleLast {α : Type} (size align off : Nat) (enc : Enc α) : Enc α where
  size := size
  align := align
  encode a := Enc.fields size [(off, enc.encode a)]
  decode bs := @Enc.decodeAt _ enc bs off

/-- A field at offset `off` before the fields of `rest`, which spans the whole tuple. -/
@[instance_reducible] def Enc.tupleCons {α β : Type} (off : Nat) (enc : Enc α) (rest : Enc β) : Enc (α × β) where
  size := rest.size
  align := rest.align
  encode p := writeBytes (rest.encode p.2) off (enc.encode p.1)
  decode bs := do pure ((← @Enc.decodeAt _ enc bs off), (← rest.decode bs))

/-! ## The storage dictionary of a struct from its fields' dictionaries

A struct `σ` with fields of types `A, B, C` (in declaration order) at the exporter's offsets is
stored as its fields' bytes at those offsets, every other byte undefined, and decoded field by
field in declaration order (`Air2Lean/Emit.lean`'s `emitEnc`). `Enc.record` states that once for
every struct and every choice of field dictionaries, over the right-nested tuple `A × B × C` of
its fields (`toFields`, `ofFields`) and the fields' parts
`Parts.cons o₀ a (Parts.cons o₁ b (Parts.last o₂ c))`.

Every struct's registered instance (`emitEnc`) is `Enc.record` at its fields' storage
dictionaries: its `encode` unfolds to `Enc.fields size [(o₀, a.encode v.f₀), …]`, and its
`decode` to the binds `do pure { f₀ := ← decodeAt bs o₀, … }` in declaration order
(`record_encode`, `record_decode`; `tests/roadmap/tuple-memory/TupleMemory/RecordShape.lean`
checks the instances equal on generated structs). A Zig ≤0.16 representation cast binds
`Enc.record` at the cast's own field dictionaries instead (`emitStorageEnc`'s `reprOpt`: an
error's code in the compilation's numbering, an optional's flag rule), only for its two operands,
and only where a field's dictionary differs; so the two dictionaries of a struct differ in nothing
but those field dictionaries. A struct without fields keeps its own instance
(`Enc.fields size []`, `pure {}`).

The fields are an inductive family and `parts`/`decode` functions on it (not a structure of the
two): a field's decode then unfolds by its defining equation, so the elaborator's definitional
unfolding reaches the binds of the old shape (a projection of a structure-valued definition does
not unfold there, and `rfl` against the `do` block fails). -/

/-- The fields `τ` (a right-nested tuple) of a struct: each field's offset and dictionary, in
declaration order. -/
inductive Enc.Parts : Type → Type 1 where
  /-- The last field, at offset `off` (a one-field struct is this alone). -/
  | last {α : Type} (off : Nat) (enc : Enc α) : Enc.Parts α
  /-- A field at offset `off` before the fields of `rest`. -/
  | cons {α β : Type} (off : Nat) (enc : Enc α) (rest : Enc.Parts β) : Enc.Parts (α × β)

/-- Each field's bytes at its offset. -/
@[simp] def Enc.Parts.parts : {τ : Type} → Enc.Parts τ → τ → List (Nat × Array Byte)
  | _, .last off enc, a => [(off, enc.encode a)]
  | _, .cons off enc rest, p => (off, enc.encode p.1) :: rest.parts p.2

/-- The fields decoded in declaration order, then passed on (`k`). -/
@[simp] def Enc.Parts.decode {σ : Type} :
    {τ : Type} → Enc.Parts τ → Array Byte → (τ → Result σ) → Result σ
  | _, .last off enc, bs, k => @Enc.decodeAt _ enc bs off >>= k
  | _, .cons off enc rest, bs, k =>
    @Enc.decodeAt _ enc bs off >>= fun a => rest.decode bs fun b => k (a, b)

/-- A struct of `size` bytes and alignment `align` stored as its fields `ps`. -/
@[instance_reducible] def Enc.record {σ τ : Type} (size align : Nat) (toFields : σ → τ)
    (ofFields : τ → σ) (ps : Enc.Parts τ) : Enc σ where
  size := size
  align := align
  encode v := Enc.fields size (ps.parts (toFields v))
  decode bs := ps.decode bs fun t => pure (ofFields t)

theorem Enc.record_encode {σ τ : Type} (size align : Nat) (toFields : σ → τ) (ofFields : τ → σ)
    (ps : Enc.Parts τ) (v : σ) :
    (Enc.record size align toFields ofFields ps).encode v = Enc.fields size (ps.parts (toFields v)) :=
  rfl

theorem Enc.record_decode {σ τ : Type} (size align : Nat) (toFields : σ → τ) (ofFields : τ → σ)
    (ps : Enc.Parts τ) (bs : Array Byte) :
    (Enc.record size align toFields ofFields ps).decode bs = ps.decode bs fun t => pure (ofFields t) :=
  rfl

/-! ### A struct decoded from its fields' values

`Enc.Parts.Reads ps bs t`: the fields `ps` read the values `t` from `bs`. Each field gives its
value by its own decode at its offset (`Enc.Parts.Reads.last`, `Enc.Parts.Reads.cons`), and the
struct then decodes to the struct of those values (`Enc.record_decode_of_reads`); a struct inside
a struct is a field at an offset (`Enc.record_decodeAt_of_reads`), whose fields read the outer
bytes at the sum of the offsets (`Enc.decodeAt_extract`). Padding is not read. These hold for
every struct the translator registers (`Air2Lean/Emit.lean`'s `emitEnc`), at every Zig version. -/

/-- The fields `ps` read the values `t` from `bs`: the decode passes `t` on, whatever the
continuation. -/
structure Enc.Parts.Reads {τ : Type} (ps : Enc.Parts τ) (bs : Array Byte) (t : τ) : Prop where
  decode_eq : ∀ {σ : Type} (k : τ → Result σ), ps.decode bs k = k t

/-- The last field reads the value its decode at its offset gives. -/
theorem Enc.Parts.Reads.last {α : Type} {off : Nat} {enc : Enc α} {bs : Array Byte} {a : α}
    (h : @Enc.decodeAt _ enc bs off = pure a) : (Enc.Parts.last off enc).Reads bs a :=
  ⟨fun k => by simp only [Enc.Parts.decode, h, pure_bind]⟩

/-- A field before `rest` reads the value its decode at its offset gives, then `rest` its own. -/
theorem Enc.Parts.Reads.cons {α β : Type} {off : Nat} {enc : Enc α} {rest : Enc.Parts β}
    {bs : Array Byte} {a : α} {t : β} (h : @Enc.decodeAt _ enc bs off = pure a)
    (hr : rest.Reads bs t) : (Enc.Parts.cons off enc rest).Reads bs (a, t) :=
  ⟨fun k => by simp only [Enc.Parts.decode, h, pure_bind]; exact hr.decode_eq _⟩

/-- **A struct decodes to the struct of its fields' values.** -/
theorem Enc.record_decode_of_reads {σ τ : Type} {size align : Nat} {toFields : σ → τ}
    {ofFields : τ → σ} {ps : Enc.Parts τ} {bs : Array Byte} {t : τ} (h : ps.Reads bs t) :
    (Enc.record size align toFields ofFields ps).decode bs = pure (ofFields t) :=
  h.decode_eq _

/-- A struct at offset `o`: its fields read the struct's bytes. -/
theorem Enc.record_decodeAt_of_reads {σ τ : Type} {size align : Nat} {toFields : σ → τ}
    {ofFields : τ → σ} {ps : Enc.Parts τ} {bs : Array Byte} {o : Nat} {t : τ}
    (h : ps.Reads (bs.extract o (o + size)) t) :
    @Enc.decodeAt _ (Enc.record size align toFields ofFields ps) bs o = pure (ofFields t) :=
  h.decode_eq _

/-- A value at offset `o'` of the `n` bytes at `o` is the value at `p = o + o'`, when it lies
inside them (`p` and both facts on numbers, so that a field's decode is stated at its absolute
offset). -/
theorem Enc.decodeAt_extract {α : Type} [Enc α] {bs : Array Byte} {o o' n p : Nat}
    (hp : o + o' = p) (h : o' + Enc.size α ≤ n) :
    Enc.decodeAt (α := α) (bs.extract o (o + n)) o' = Enc.decodeAt bs p := by
  unfold Enc.decodeAt
  rw [Array.extract_extract, Nat.min_eq_left (by omega), ← Nat.add_assoc, hp]

/-- A struct of one field at offset `o` decodes to its field's value, read at the absolute offset
`p = o + off` (`Enc.record_decodeAt_of_reads` and `Enc.decodeAt_extract` in one step: a std
wrapper such as `atomic.Value` or `Thread.Mutex`). -/
theorem Enc.record_decodeAt_last {σ α : Type} {size align off o p : Nat} {toFields : σ → α}
    {ofFields : α → σ} {enc : Enc α} {bs : Array Byte} {a : α} (hp : o + off = p)
    (hfit : off + enc.size ≤ size) (h : @Enc.decodeAt _ enc bs p = pure a) :
    @Enc.decodeAt _ (Enc.record size align toFields ofFields (.last off enc)) bs o = pure (ofFields a) :=
  Enc.record_decodeAt_of_reads (.last ((@Enc.decodeAt_extract _ enc _ _ _ _ _ hp hfit).trans h))

/-- An integer field at `o` whose bytes `[o, e)` give `a` (`e` its end, a fact on numbers). -/
theorem Enc.decodeAt_int {n o e : Nat} {bs : Array Byte} {a : BitVec n} (he : o + intSize n = e)
    (h : (intOfBytes n (bs.extract o e)).run = some (.ok a)) : Enc.decodeAt bs o = pure a := by
  show intOfBytes n (bs.extract o (o + intSize n)) = pure a
  rw [he]; exact h

/-! ## The storage dictionary of a tagged union from its tag's and its payloads' dictionaries

A tagged union `σ` whose tag has type `T` is stored as the tag at its offset and the active
field's payload at the payload offset (`Check.lean`'s `unionLayout`), every other byte undefined
(the bytes of a `void` payload, of an inactive field and of a payload that a retag left undefined,
MM-13, included); a decode reads the tag, then the payload of the field it names (a tag of a
`noreturn` field: `.illegal`). `Enc.tagged` states that once for every tagged union, at every tag
dictionary, over its arms `Enc.Arms`: the active payload's bytes and the decode of the payload a
tag names.

A union's arms are its generated `encArms` (`Air2Lean/Emit.lean`'s `emitEnc`), a function of its
payloads' dictionaries, one argument for each field with a payload. The registered instance is
`Enc.tagged` at the registered payload dictionaries; a Zig ≤0.16 representation cast binds
`Enc.tagged` at the same arms with the cast's own payload dictionaries (`emitStorageEnc`'s
`reprOpt`), so the two dictionaries of a union differ in nothing but those arguments. -/

/-- The arms of a tagged union `σ` whose tag has type `T`: the active payload's bytes at its
offset (none for a `void` payload or one not defined yet), and the value whose tag is `t`, its
payload decoded from `bs`. -/
structure Enc.Arms (σ T : Type) where
  parts : σ → List (Nat × Array Byte)
  decode : T → Array Byte → Result σ

/-- A tagged union of `size` bytes and alignment `align`: the tag `tagOf v` (dictionary `tag`) at
`tagOff`, the active payload as `arms` gives it. -/
@[instance_reducible] def Enc.tagged {σ T : Type} (size align tagOff : Nat) (tag : Enc T)
    (tagOf : σ → T) (arms : Enc.Arms σ T) : Enc σ where
  size := size
  align := align
  encode v := Enc.fields size ((tagOff, tag.encode (tagOf v)) :: arms.parts v)
  decode bs := @Enc.decodeAt _ tag bs tagOff >>= fun t => arms.decode t bs

theorem Enc.tagged_encode {σ T : Type} (size align tagOff : Nat) (tag : Enc T) (tagOf : σ → T)
    (arms : Enc.Arms σ T) (v : σ) :
    (Enc.tagged size align tagOff tag tagOf arms).encode v =
      Enc.fields size ((tagOff, tag.encode (tagOf v)) :: arms.parts v) :=
  rfl

theorem Enc.tagged_decode {σ T : Type} (size align tagOff : Nat) (tag : Enc T) (tagOf : σ → T)
    (arms : Enc.Arms σ T) (bs : Array Byte) :
    (Enc.tagged size align tagOff tag tagOf arms).decode bs =
      (@Enc.decodeAt _ tag bs tagOff >>= fun t => arms.decode t bs) :=
  rfl

end Zig
