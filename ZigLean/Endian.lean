import ZigLean.Mem.Null
import ZigLean.Packed
import ZigLean.Vec

/-!
# Byte order (T03)

The target's byte order as a parameter: `ByteOrder.little` (x86_64, aarch64) or
`ByteOrder.big` (s390x). It fixes the order of an integer's value bytes in memory, and so of
every type whose bytes are an integer's: floats, a slice's length, enums, packed structs (their
backing integer), bit-pointer hosts and vectors.

A big-endian `uN` has the bytes of the little-endian `uN` in reverse order: the most significant
byte first, so the partly used byte of a `uN` with `N % 8 ≠ 0` (`Byte.part`) comes first. Padding
up to the ABI size (`intSize`) follows the value bytes at both orders, as Zig's
`Value.writeToMemory` writes `(N + 7) / 8` bytes at offset 0.

The definitions of `ZigLean/Mem/Enc.lean`, `Packed.lean` and `Vec.lean` remain the little-endian
model. Each order-parameterized definition here is that model at `.little` by `rfl`
(`intEncOf_little`, `loadBitsOf_little`, …), so little-endian generated code keeps its terms and
proofs. Generated code for a big-endian profile opens `Zig.BigEndian`, whose scoped instances
take priority over the global little-endian ones (`docs/generated-code.md` §Byte order).

Pointer and error bytes are symbolic (`Byte.ptrFrag p i`, `Byte.errFrag e i`): `i` names the
byte's position in the stored value, and no integer read accepts such a byte. Their encodings are
the same at both orders; the order of their fragments is not observable.

The target's alignment cap is the last parameter of these encodings (`capAlign`): a target may
align an integer, a float or a vector below its natural alignment, and the ABI size of an integer
follows (`intSizeAt`). `none` is the reference model (x86_64) by `rfl`.
-/

namespace Zig

/-- The byte order of a target profile (`profile.endian`). -/
inductive ByteOrder where
  | little
  | big
  deriving DecidableEq, Repr, Inhabited

namespace ByteOrder

/-- The value bytes of an integer at this order, from its little-endian value bytes. -/
@[inline] def arrange : ByteOrder → Array Byte → Array Byte
  | .little, bs => bs
  | .big, bs => bs.reverse

@[simp] theorem arrange_little (bs : Array Byte) : ByteOrder.little.arrange bs = bs := rfl
@[simp] theorem arrange_big (bs : Array Byte) : ByteOrder.big.arrange bs = bs.reverse := rfl

theorem arrange_arrange (o : ByteOrder) (bs : Array Byte) : o.arrange (o.arrange bs) = bs := by
  cases o <;> simp

@[simp] theorem size_arrange (o : ByteOrder) (bs : Array Byte) : (o.arrange bs).size = bs.size := by
  cases o <;> simp

/-- The value bytes of a value stored as consecutive integer words of the byte widths `ws`, lowest
word first, each at this order, from its little-endian value bytes; the bytes past them form one
last word, so `[]` is one integer (`arrange`). At `.little` every `ws` gives the bytes unchanged.
Zig 0.17 stores an `f80` off x86 as a 64-bit mantissa word then a 16-bit sign and exponent word
(`[8, 2]`, `floatEncOf`). -/
def arrangeWords (o : ByteOrder) : List Nat → Array Byte → Array Byte
  | [], bs => o.arrange bs
  | k :: ks, bs => o.arrange (bs.extract 0 k) ++ arrangeWords o ks (bs.extract k bs.size)

@[simp] theorem arrangeWords_nil (o : ByteOrder) (bs : Array Byte) :
    o.arrangeWords [] bs = o.arrange bs := rfl

end ByteOrder

/-! ## Alignment caps

A target caps the natural alignment of some types (`tests/roadmap/big-endian/wide_align.zig`,
`docs/profiles.md` §Alignment caps): Zig aligns an integer to its byte count rounded up to a power of
two, at most `std.Target.cMaxIntAlignment` (16 on x86_64, 8 on s390x and, up to Zig 0.14.1, on
mips64); `f128` to C's `long double` (8 on s390x); a vector to its size, at most 8 on s390x from
Zig 0.17.0 (its baseline CPU has the vector facility). `c` is that cap, `none` where the target
has none below the reference model's. -/

/-- The alignment `a` under the cap `c`. -/
def capAlign : Option Nat → Nat → Nat
  | none, a => a
  | some c, a => Nat.min a c

/-- The alignment of `uN`/`iN` under the cap `c` (`intAlign` at `none`). -/
def intAlignAt (c : Option Nat) (n : Nat) : Nat := capAlign c (intAlign n)

/-- The ABI size of `uN`/`iN` under the cap `c`: the byte count rounded up to the alignment
(`intSize` at `none`, by `rfl`). -/
def intSizeAt (c : Option Nat) (n : Nat) : Nat := alignUp ((n + 7) / 8) (intAlignAt c n)

@[simp] theorem capAlign_none (a : Nat) : capAlign none a = a := rfl
@[simp] theorem intSizeAt_none (n : Nat) : intSizeAt none n = intSize n := rfl
@[simp] theorem intAlignAt_none (n : Nat) : intAlignAt none n = intAlign n := rfl

/-- A cap a target can have: a power of two up to 16 (`std.Target.cMaxIntAlignment`), or none. -/
def capValid : Option Nat → Bool
  | none => true
  | some c => c == 1 || c == 2 || c == 4 || c == 8 || c == 16

/-! ## Integers and floats -/

/-- The value bytes of `v` at order `o` (`intBytes` at `.little`). -/
def intBytesOf (o : ByteOrder) {n : Nat} (v : BitVec n) : Array Byte := o.arrange (intBytes v)

/-- The integer in the first `(n + 7) / 8` bytes at order `o` (`intOfBytes` at `.little`). -/
def intOfBytesOf : ByteOrder → (n : Nat) → Array Byte → (trunc : Bool) → Result (BitVec n)
  | .little, n, bs, trunc => intOfBytes n bs trunc
  | .big, n, bs, trunc => intOfBytes n (bs.extract 0 ((n + 7) / 8)).reverse trunc

theorem intBytesOf_little {n : Nat} (v : BitVec n) : intBytesOf .little v = intBytes v := rfl
theorem intOfBytesOf_little (n : Nat) (bs : Array Byte) (t : Bool) :
    intOfBytesOf .little n bs t = intOfBytes n bs t := rfl

/-- `uN`/`iN` at order `o` and alignment cap `c`: the value bytes, then undefined padding up to
`intSizeAt c n`. -/
@[instance_reducible] def intEncOf (o : ByteOrder) (n : Nat) (c : Option Nat := none) :
    Enc (BitVec n) where
  size := intSizeAt c n
  align := intAlignAt c n
  encode v := padTo (intSizeAt c n) (intBytesOf o v)
  decode bs := intOfBytesOf o n bs false

/-- The little-endian instance is the existing `Enc (BitVec n)` (`ZigLean/Mem/Enc.lean`). -/
theorem intEncOf_little (n : Nat) : intEncOf .little n = (inferInstance : Enc (BitVec n)) := rfl

/-- `v` extended to `m` bits: sign-extended if `signed`, else zero-extended. -/
def intExtend (signed : Bool) {n : Nat} (m : Nat) (v : BitVec n) : BitVec m :=
  if signed then v.signExtend m else v.setWidth m

/-- `uN`/`iN` with padding bits (`N ≠ 8 * intSize N`: `u10`, `i24`, an `enum(u24)` tag) at order
`o`, as Zig 0.17.1 stores and loads it (`docs/architecture-audit/enc-exactness.md`). A store writes
the whole ABI integer, zero- or sign-extended (`FuncGen.store`), so every byte is defined and, at
`.big`, the padding comes first; a load reads the ABI integer and truncates it with
`trunc nuw`/`trunc nsw` (`FuncGen.load`), which is poison unless the padding is that extension.
A decode therefore needs every bit defined and the padding equal to the extension of the value
bits, else `.unspecified`. Up to 0.16.0 a load ignores the padding and a store leaves it
unspecified: `intEncOf`. The ABI integer is the one of the size under the cap `c`. -/
@[instance_reducible] def intEncExt (o : ByteOrder) (signed : Bool) (n : Nat)
    (c : Option Nat := none) : Enc (BitVec n) where
  size := intSizeAt c n
  align := intAlignAt c n
  encode v := (intEncOf o (8 * intSizeAt c n) c).encode (intExtend signed (8 * intSizeAt c n) v)
  decode bs := do
    let x ← (intEncOf o (8 * intSizeAt c n) c).decode bs
    let v := x.setWidth n
    if intExtend signed (8 * intSizeAt c n) v = x then pure v else throw .unspecified

/-- `bool` as Zig's LLVM backend up to 0.16.0 stores it: `store i1` (`FuncGen.store`; `bool` is
not `isAbiInt`), which defines bit 0 and leaves bits 1 to 7 unspecified (LLVM LangRef, `store`).
The byte is `Byte.mask 1`: bit 0 defined, so an integer read of it is `.unspecified`, where the
registered `Enc Bool` (Zig 0.17's `store i8` of the zero extension, the self-hosted x86_64
backend) defines all 8 bits. `Byte.ofDefBits` writes the same defined bits as `.part 1`, so
`.mask 1` marks the byte of a `store i1` and no other write.

A load is `load i1` (`loadTruncate`), which LangRef defines only on a byte that a `store i1`
wrote: the byte `.mask 1 b` reads `b`. On the byte `.int 0`/`.int 1` (a `u8` store, an atomic
`u8` store, `memset`) it reads bit 0 by premise TRU-07 (`docs/premises.md`; the native rows of
`tests/roadmap/enc-exactness`). A byte with a set bit above bit 0 is no `bool` (`.illegal`).
Every other byte is `.unspecified`: `.part 1` too, whose bits 1 to 7 a bit-pointer store over
`undefined` leaves holding whatever the memory held, which `load i1` reads as no `bool`
(`docs/architecture-audit/enc-exactness.md`, row `bool`). -/
@[instance_reducible] def boolEncLoose : Enc Bool where
  size := 1
  align := 1
  encode b := #[.mask 1 (if b then 1 else 0)]
  decode bs := match (bs[0]? : Option Byte) with
    | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
    | some (.mask d x) =>
      if d ≠ 1 then throw .unspecified
      else if x = 0 then pure false else if x = 1 then pure true else throw .illegal
    | _ => throw .unspecified

/-- A float at order `o` and alignment cap `c`: the bytes of its bits as an integer of the same
width, a NaN's bits undefined (`Float.detMask`); with words `ws` (`ByteOrder.arrangeWords`), as
those integer words: Zig 0.17's `f80` off x86 is `[8, 2]` (`Dialect.f80Words`). -/
@[instance_reducible] def floatEncOf (o : ByteOrder) (fmt : FloatFmt) (c : Option Nat := none)
    (ws : List Nat := []) : Enc (Float fmt) where
  size := intSizeAt c fmt.width
  align := intAlignAt c fmt.width
  encode v := padTo (intSizeAt c fmt.width) (o.arrangeWords ws (maskedBytes v.bits v.detMask))
  decode bs := do
    pure ⟨← match ws with
      | [] => intOfBytesOf o fmt.width bs false
      | ws => intOfBytes fmt.width (o.arrangeWords ws (bs.extract 0 ((fmt.width + 7) / 8))) false⟩

/-- The dictionary of the bits of a float that `floatEncOf` stores with the same order, cap and words: all of
them determined. A NaN constant is stored through it (`docs/floats.md` §NaN in memory), and a float load of
its bytes gives the constant (`floatEncOf_decode_wordsEncOf`). Without words it is `intEncOf`. -/
@[instance_reducible] def wordsEncOf (o : ByteOrder) (n : Nat) (c : Option Nat := none)
    (ws : List Nat := []) : Enc (BitVec n) where
  size := intSizeAt c n
  align := intAlignAt c n
  encode v := padTo (intSizeAt c n) (o.arrangeWords ws (intBytes v))
  decode bs := match ws with
    | [] => intOfBytesOf o n bs false
    | ws => intOfBytes n (o.arrangeWords ws (bs.extract 0 ((n + 7) / 8))) false

theorem wordsEncOf_nil (o : ByteOrder) (n : Nat) (c : Option Nat) :
    wordsEncOf o n c [] = intEncOf o n c := rfl

theorem floatEncOf_little (fmt : FloatFmt) :
    floatEncOf .little fmt = (inferInstance : Enc (Float fmt)) := rfl

/-! ## Slices

A slice is its pointer (symbolic bytes, the same at both orders), then its `usize` length at the
profile's order. -/

@[instance_reducible] def sliceEncOf (o : ByteOrder) : Enc Slice where
  size := 16
  align := 8
  encode s := Enc.encode s.ptr ++ (intEncOf o 64).encode s.len
  decode bs := do
    pure ⟨← Enc.decode (bs.extract 0 8), ← (intEncOf o 64).decode (bs.extract 8 16)⟩

theorem sliceEncOf_little : sliceEncOf .little = (inferInstance : Enc Slice) := rfl

@[instance_reducible] def optSliceEncOf (o : ByteOrder) : Enc (Option Slice) where
  size := 16
  align := 8
  encode
    | none => Array.replicate 8 (.int 0) ++ Array.replicate 8 .undef
    | some s => (sliceEncOf o).encode s
  decode bs :=
    if bs.extract 0 8 == Array.replicate 8 (.int 0) then pure none
    else some <$> (sliceEncOf o).decode bs

theorem optSliceEncOf_little : optSliceEncOf .little = (inferInstance : Enc (Option Slice)) := rfl

/-- A nullable slice (`[]allowzero T`, `nullableSliceEnc`) at order `o`: its pointer half a stored
nullable pointer, its length half the `usize` at `o`. (`nullableSliceEncOf` is the one of a pointer
width.) -/
@[instance_reducible] def nullableSliceEncAt (o : ByteOrder) : Enc Slice where
  size := 16
  align := 8
  encode s := nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len
  decode bs := do
    pure ⟨← nullablePtrEnc.decode (bs.extract 0 8), ← (intEncOf o 64).decode (bs.extract 8 16)⟩

theorem nullableSliceEncAt_little : nullableSliceEncAt .little = nullableSliceEnc := rfl

/-! ## Vectors

A vector in memory is the integer of its packed lanes (`Vec.packBits`). At `.big` the first lane
is the most significant: the lanes are packed in reverse order, then stored as a big-endian
integer. For lanes of a whole number of bytes this is lane 0's big-endian bytes first, then lane 1's,
…, as LLVM stores `<n x iW>` on a big-endian target. For other lanes (`u9`, `u12`, `bool`) the
integer's partly used byte comes first, as natively at every supported Zig version
(`tests/roadmap/big-endian/vector_lanes.zig` on s390x and mips64). -/

/-- The packed integer of the lanes of `v` at order `o`. -/
def Vec.packBitsOf (o : ByteOrder) {α : Type} {n : Nat} (w : Nat) (toBits : α → BitVec w)
    (v : Vec α n) : BitVec (n * w) :=
  match o with
  | .little => v.packBits w toBits
  | .big => (⟨v.lanes.reverse⟩ : Vec α n).packBits w toBits

/-- The lanes of the packed integer `x` at order `o`. -/
def Vec.unpackBitsOf (o : ByteOrder) {α : Type} (n w : Nat) (ofBits : BitVec w → α) (x : Nat) :
    Vec α n :=
  match o with
  | .little => ⟨Vector.ofFn fun i => ofBits (laneOf w x i)⟩
  | .big => ⟨(Vector.ofFn fun i => ofBits (laneOf w x i)).reverse⟩

/-- `Vec.packedEnc` at order `o` and alignment cap `c` (the size stays `packedVecLayout`). -/
@[reducible] def Vec.packedEncOf (o : ByteOrder) {α : Type} (n w : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) (c : Option Nat := none) : Enc (Vec α n) where
  size := packedVecLayout n w
  align := capAlign c (packedVecLayout n w)
  encode v := padTo (packedVecLayout n w) (intBytesOf o (Vec.packBitsOf o w toBits v))
  decode bs := do
    let x ← intOfBytesOf o (n * w) bs false
    pure (Vec.unpackBitsOf o n w ofBits x.toNat)

theorem Vec.packedEncOf_little {α : Type} (n w : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) :
    Vec.packedEncOf .little n w toBits ofBits = Vec.packedEnc n w toBits ofBits := rfl

/-- `@Vector(n, fW)` at order `o`: `Vec.packedEncOf` of the lanes' bits, a NaN lane's bits
undefined (`Float.detMask`). -/
@[reducible] def Vec.floatEncOf (o : ByteOrder) (fmt : FloatFmt) (n : Nat) (c : Option Nat := none) :
    Enc (Vec (Float fmt) n) :=
  { Vec.packedEncOf o n fmt.width Float.bits Float.mk c with
    encode v := padTo (packedVecLayout n fmt.width) (o.arrange
      (maskedBytes (Vec.packBitsOf o fmt.width Float.bits v) (Vec.packBitsOf o fmt.width Float.detMask v))) }

theorem Vec.floatEncOf_little (fmt : FloatFmt) (n : Nat) :
    Vec.floatEncOf .little fmt n = (inferInstance : Enc (Vec (Float fmt) n)) := rfl

/-- `@Vector(n, bool)` at order `o`: `Vec.packedEncOf` of the lanes' bits. -/
@[reducible] def Vec.boolEncOf (o : ByteOrder) (n : Nat) (c : Option Nat := none) : Enc (Vec Bool n) :=
  Vec.packedEncOf o n 1 boolBit (· == 1#1) c

theorem Vec.boolEncOf_little (n : Nat) :
    Vec.boolEncOf .little n = (inferInstance : Enc (Vec Bool n)) := rfl

/-! ## Lane pointers

A lane pointer `&v[i]` into a bit-packed vector is a bit-pointer whose host is the vector's
packed integer (`Zig.loadLane`, `ZigLean/Packed.lean`). At `.big` lane `i` of `n` lanes of `w`
bits sits at bit `(n - 1 - i) * w` of that integer (`laneBitOf`, the translator's
`lanePtrLayout`), and the access reads the host bytes in little-endian order (`ByteOrder.arrange`)
as `loadBitsOf` does. -/

/-- The bit offset of lane `i` of `n` lanes of `w` bits in their packed integer at order `o`. -/
def laneBitOf (o : ByteOrder) (n w i : Nat) : Nat :=
  match o with
  | .little => i * w
  | .big => (n - 1 - i) * w

/-- `loadLane` at order `o`. -/
def loadLaneOf (o : ByteOrder) (α : Type) {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) : MemM α := do
  let bs ← loadBytes p hostSize align
  let bs := o.arrange bs
  if laneDefined bs bitOffset n then Packed.ofBits? (BitVec.ofNat n (hostVal bs >>> bitOffset))
  else throw .unspecified

/-- `storeLane` at order `o`. -/
def storeLaneOf (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) (v : α) : MemM Unit := do
  let bs ← loadBytes p hostSize align
  storeBytes p align
    (o.arrange ((o.arrange bs).mapIdx fun k b => b.setLane k bitOffset n (Packed.toBits v).toNat))

/-- `storeLaneAt` at order `o`: the store through the lane pointer of lane `i`. -/
def storeLaneAtOf (o : ByteOrder) {α : Type} {w : Nat} [Packed α w] (lanes hostSize align : Nat)
    (p : Ptr) (i : BitVec 64) (v : α) : MemM Unit :=
  if i.toNat < lanes then storeLaneOf o hostSize align (laneBitOf o lanes w i.toNat) p v
  else throw .illegal

theorem loadLaneOf_little (α : Type) {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) : loadLaneOf .little α hostSize align bitOffset p = loadLane α hostSize align bitOffset p :=
  rfl

theorem storeLaneOf_little {α : Type} {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) (v : α) :
    storeLaneOf .little hostSize align bitOffset p v = storeLane hostSize align bitOffset p v := rfl

theorem storeLaneAtOf_little {α : Type} {w : Nat} [Packed α w] (lanes hostSize align : Nat)
    (p : Ptr) (i : BitVec 64) (v : α) :
    storeLaneAtOf .little lanes hostSize align p i v = storeLaneAt lanes hostSize align p i v := rfl

/-! ## Bit-pointers

The host of a bit-pointer is an integer of `hostSize` bytes at the profile's order; the field's
bit offset counts from its least significant bit at both orders (the exporter's `bit_offset`).
The access reads the host bytes, puts them in little-endian order (`ByteOrder.arrange`, its own
inverse), and reads or writes the field's bits as `ZigLean/Packed.lean` does. -/

/-- `loadBits` at order `o`. -/
def loadBitsOf (o : ByteOrder) (α : Type) {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) : MemM α := do
  let bs ← loadBytes p hostSize align
  match readBits (o.arrange bs) bitOffset n with
  | some b => Packed.ofBits? b
  | none => throw .unspecified

/-- `storeBits` at order `o`. -/
def storeBitsOf (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) (v : α) : MemM Unit := do
  let bs ← loadBytes p hostSize align
  storeBytes p align (o.arrange (writeField (o.arrange bs) bitOffset (Packed.defBits? v)))

/-- `storeUndefBits` at order `o`. -/
def storeUndefBitsOf (o : ByteOrder) (n hostSize align bitOffset : Nat) (p : Ptr) : MemM Unit := do
  let bs ← loadBytes p hostSize align
  storeBytes p align (o.arrange (writeField (o.arrange bs) bitOffset (none : Option (BitVec n))))

theorem loadBitsOf_little (α : Type) {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) : loadBitsOf .little α hostSize align bitOffset p = loadBits α hostSize align bitOffset p :=
  rfl

theorem storeBitsOf_little {α : Type} {n : Nat} [Packed α n] (hostSize align bitOffset : Nat)
    (p : Ptr) (v : α) :
    storeBitsOf .little hostSize align bitOffset p v = storeBits hostSize align bitOffset p v := rfl

theorem storeUndefBitsOf_little (n hostSize align bitOffset : Nat) (p : Ptr) :
    storeUndefBitsOf .little n hostSize align bitOffset p = storeUndefBits n hostSize align bitOffset p :=
  rfl

/-! ## The big-endian instances

Generated code for a big-endian profile opens `Zig.BigEndian`. Its instances have a priority above
every global `Enc` instance of these types, so a struct, enum, optional, array or error-union
encoding that the generated code builds from them is big-endian too. -/

namespace BigEndian
scoped instance (priority := 20000) encBitVec {n : Nat} : Enc (BitVec n) := intEncOf .big n
scoped instance (priority := 20000) encFloat {fmt : FloatFmt} : Enc (Float fmt) := floatEncOf .big fmt
scoped instance (priority := 20000) encSlice : Enc Slice := sliceEncOf .big
scoped instance (priority := 20000) encOptSlice : Enc (Option Slice) := optSliceEncOf .big
scoped instance (priority := 20000) encVecBitVec {w n : Nat} : Enc (Vec (BitVec w) n) :=
  Vec.packedEncOf .big n w id id
scoped instance (priority := 20000) encVecFloat {fmt : FloatFmt} {n : Nat} : Enc (Vec (Float fmt) n) :=
  Vec.floatEncOf .big fmt n
scoped instance (priority := 20000) encVecBool {n : Nat} : Enc (Vec Bool n) := Vec.boolEncOf .big n
end BigEndian

end Zig
