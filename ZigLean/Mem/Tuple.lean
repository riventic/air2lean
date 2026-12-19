import ZigLean.Mem.Enc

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

A struct's registered instance (`emitEnc`) is `Enc.record` at its fields' storage dictionaries,
definitionally: its `encode` is `Enc.fields size [(o₀, a.encode v.f₀), …]`, and its `decode`
the same binds in the same order (`record_encode`, `record_decode`). A Zig ≤0.16 representation
cast binds `Enc.record` at the cast's own field dictionaries instead (`emitStorageEnc`'s
`reprOpt`: an error's code in the compilation's numbering, an optional's flag rule), only for its
two operands, and only where a field's dictionary differs; so the two dictionaries of a struct
differ in nothing but those field dictionaries. -/

/-- The fields `τ` (a right-nested tuple) of a struct `σ`: each field's bytes at its offset, and
the fields decoded in declaration order, then passed on (`k`). -/
structure Enc.Parts (σ τ : Type) where
  parts : τ → List (Nat × Array Byte)
  decode : Array Byte → (τ → Result σ) → Result σ

/-- The last field, at offset `off` (a one-field struct is this alone). -/
@[instance_reducible] def Enc.Parts.last {σ α : Type} (off : Nat) (enc : Enc α) : Enc.Parts σ α where
  parts a := [(off, enc.encode a)]
  decode bs k := @Enc.decodeAt _ enc bs off >>= k

/-- A field at offset `off` before the fields of `rest`. -/
@[instance_reducible] def Enc.Parts.cons {σ α β : Type} (off : Nat) (enc : Enc α)
    (rest : Enc.Parts σ β) : Enc.Parts σ (α × β) where
  parts p := (off, enc.encode p.1) :: rest.parts p.2
  decode bs k := @Enc.decodeAt _ enc bs off >>= fun a => rest.decode bs fun b => k (a, b)

/-- A struct of `size` bytes and alignment `align` stored as its fields `ps`. -/
@[instance_reducible] def Enc.record {σ τ : Type} (size align : Nat) (toFields : σ → τ)
    (ofFields : τ → σ) (ps : Enc.Parts σ τ) : Enc σ where
  size := size
  align := align
  encode v := Enc.fields size (ps.parts (toFields v))
  decode bs := ps.decode bs fun t => pure (ofFields t)

theorem Enc.record_encode {σ τ : Type} (size align : Nat) (toFields : σ → τ) (ofFields : τ → σ)
    (ps : Enc.Parts σ τ) (v : σ) :
    (Enc.record size align toFields ofFields ps).encode v = Enc.fields size (ps.parts (toFields v)) :=
  rfl

theorem Enc.record_decode {σ τ : Type} (size align : Nat) (toFields : σ → τ) (ofFields : τ → σ)
    (ps : Enc.Parts σ τ) (bs : Array Byte) :
    (Enc.record size align toFields ofFields ps).decode bs = ps.decode bs fun t => pure (ofFields t) :=
  rfl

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
