import ZigLean.Mem.Enc

/-!
# The storage dictionary of a tuple

A tuple `struct { A, B, C }` is the right-nested `A × B × C` (`Air2Lean/Emit.lean`'s `emitTy`) at
the exporter's field offsets, which need not be in field order. Its dictionary is built from the
last field to the first: `tupleCons o₀ a (tupleCons o₁ b (tupleLast size align o₂ c))`. Each
level spans all `size` bytes of the tuple: its fields at their offsets in the whole tuple, every
other byte (padding, the fields of the levels around it) undefined. The field ranges are disjoint
(`Air2Lean/Check.lean`'s `checkFieldRanges`), so a level writes its field over undefined bytes.

The translator binds it (`emitStorageEnc`) in a Zig ≤0.16 representation `@bitCast` of an array
of tuples, the only tuple storage in the subset (`modelLayout`'s `tuples`;
`docs/aggregate-casts.md`).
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

end Zig
