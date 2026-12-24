import ZigLean.PackedRepr

/-!
# Packed types whose backing integer is stored extended (T03)

From Zig 0.17 the LLVM backend stores a packed struct or packed union as the whole ABI integer of
its backing integer (`FuncGen.store`: `u24` in 4 bytes, `u17` in 4, `u40` in 8), so at `.big` the
padding comes first and the value bytes last. Up to 0.16 the value bytes come first at both orders
(`Packed.encodeOf`). At `.little` the two place every value bit alike, so the definitions here are
generated only for a big-endian profile (`Dialect.packedExt`).

**Padding.** The store extends the backing integer by its signedness: a `packed struct(i24)` of
`-2` is `ff ff ff fe`, a `packed struct(u24)` of the same bits `00 ff ff fe`. The export does not
say which, so the model states the padding only where both extensions agree: zero if the top bit of
the value is a determined 0, else undefined (`Packed.extMask`). A native load is a plain `trunc`
(`FuncGen.load`, packed types) that ignores the padding, but a native copy of an aggregate keeps
the padding of its packed fields. A decode of the model therefore has no value where the padding is
not the one that a store of the value writes (`Packed.padOk`, `.unspecified`: conservative for the
plain load).

**Bit-pointers.** A field pointer's host is an integer of `host_size` = `(bits + 7) / 8` bytes. Its
loads read the ABI integer of that width and truncate it with `trunc nuw`, which is poison unless the padding
is 0; its stores write the zero extension. `loadBitsExt`/`storeBitsExt` therefore access the whole
ABI size, and padding that is not a defined 0 makes a load `.unspecified` and the bytes that a store
leaves undefined. Measured on s390x-linux:
`docs/architecture-audit/big-endian-packed-padding.md`.

A packed union's bytes at `.big` are the ops of `ZigLean/PackedRepr.lean` at the width of the
stored integer, `8 * size` instead of the union's `w` bits: `PackedU.leBytes .big (8 * size)`
reverses all of them.

`ZigLean/PackedExtLemmas.lean` has the round trips.
-/

namespace Zig

/-- The defined bits of the `m`-bit ABI integer that stores the `n` value bits `v`, of which `k`
are determined: `k`, and the padding (zero, by either extension) if the top value bit is a
determined 0. -/
def Packed.extMask {n : Nat} (v k : BitVec n) (m : Nat) : BitVec m :=
  if k.msb && !v.msb then k.signExtend m else k.setWidth m

/-- The memory image of the packed value `v` at byte order `o` and alignment cap `c`, stored
extended: the bytes of its whole ABI integer, each bit defined where `Packed.extMask` says. -/
def Packed.encodeExt (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat := none) : Array Byte :=
  o.arrange (maskedBytes ((Packed.toBits v).setWidth (8 * intSizeAt c n))
    (Packed.extMask (Packed.toBits v) (Packed.mask v) (8 * intSizeAt c n)))

/-- The ABI integer `bs` (order `o`) has the padding that `Packed.encodeExt` writes for its low `n`
bits: zero if the top one of them is a determined 0, else any. A decode needs it, so that a value
read out of an aggregate and written back has the bytes of a native copy, a `memcpy` that keeps the
padding. -/
def Packed.padOk (o : ByteOrder) (n : Nat) (bs : Array Byte) : Bool :=
  hostBit (o.arrange bs) (n - 1) != some false ||
    (List.range (8 * bs.size)).all fun j => decide (j < n) || hostBit (o.arrange bs) j == some false

/-- The `n`-bit backing integer of a packed struct at byte order `o` and alignment cap `c`, stored
extended (`Packed.encodeExt`); a load truncates the ABI integer (`Packed.padOk`). -/
@[instance_reducible] def backingEncExt (o : ByteOrder) (n : Nat) (c : Option Nat := none) :
    Enc (BitVec n) where
  size := intSizeAt c n
  align := intAlignAt c n
  encode v := Packed.encodeExt o v c
  decode bs :=
    let bs := bs.extract 0 (intSizeAt c n)
    if Packed.padOk o n bs then intOfBytes n (o.arrange bs) else throw .unspecified

/-- The bytes of an `n`-bit packed union of `size` bytes stored extended (`Packed.encodeExt`): as
they are, if their padding is the stored one (`Packed.padOk`). -/
def PackedU.decodeExt (o : ByteOrder) (n size : Nat) (bs : Array Byte) : Result (Vector Byte size) :=
  let u := Raw.ofArray size bs
  if Packed.padOk o n u.toArray then pure u else throw .unspecified

/-! ## Bit-pointer hosts -/

/-- The padding of the ABI integer `bs` (order `o`) above its low `k` bytes is a defined zero: the
condition of `trunc nuw` to `8 * k` bits. -/
def hostPadZero (o : ByteOrder) (k : Nat) (bs : Array Byte) : Bool :=
  (o.arrange bs).extract k bs.size == Array.replicate (bs.size - k) (.int 0)

/-- The `n` bits at bit `off` of the `8 * k`-bit host held in the ABI integer `bs`. -/
def readHostExt (o : ByteOrder) (k : Nat) (bs : Array Byte) (off n : Nat) : Option (BitVec n) :=
  if hostPadZero o k bs then readBits (o.arrange bs) off n else none

/-- The ABI integer `bs` of an `8 * k`-bit host after a store of `v` (`none`: undefined) to the
field at bit `off`. A host that the store cannot read (`hostPadZero`) becomes undefined. -/
def writeHostExt (o : ByteOrder) (k : Nat) (bs : Array Byte) (off : Nat) {n : Nat}
    (v : Option (BitVec n)) : Array Byte :=
  if hostPadZero o k bs then o.arrange (writeField (o.arrange bs) off v)
  else Array.replicate bs.size .undef

/-- `loadBitsOf` for a host of `k` bytes that is accessed as its ABI integer of `size` bytes. -/
def loadBitsExt (o : ByteOrder) (k : Nat) (α : Type) {n : Nat} [Packed α n]
    (size align bitOffset : Nat) (p : Ptr) : MemM α := do
  let bs ← loadBytes p size align
  match readHostExt o k bs bitOffset n with
  | some b => Packed.ofBits? b
  | none => throw .unspecified

/-- `storeBitsOf` for a host of `k` bytes that is accessed as its ABI integer of `size` bytes. -/
def storeBitsExt (o : ByteOrder) (k : Nat) {α : Type} {n : Nat} [Packed α n]
    (size align bitOffset : Nat) (p : Ptr) (v : α) : MemM Unit := do
  let bs ← loadBytes p size align
  storeBytes p align (writeHostExt o k bs bitOffset (Packed.defBits? v))

/-- `storeUndefBitsOf` for a host of `k` bytes that is accessed as its ABI integer of `size`
bytes. -/
def storeUndefBitsExt (o : ByteOrder) (k n size align bitOffset : Nat) (p : Ptr) : MemM Unit := do
  let bs ← loadBytes p size align
  storeBytes p align (writeHostExt o k bs bitOffset (none : Option (BitVec n)))

end Zig
