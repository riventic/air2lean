import ZigLean

/-! Why a local of a `packed` struct type whose fields are stored one by one is not a cell with one place per field
at every target (docs/air-semantics.md §Locals).

A cell keeps the fields that are not set apart from the others: a store to a field sets that field. A block does the
same where the field's host has no padding, at both byte orders (`readBits_arrange_writeField_same`,
`readBits_arrange_writeField_disjoint`). Where the host is accessed as a longer ABI integer (`Zig.storeBitsExt`,
`extHostSize?`: a big-endian target from 0.17, a host of 3, 5, 6 or 7 bytes), a store into undefined bytes leaves all of them undefined, since the padding is
no zero, so that a later read of the stored field is `.unspecified`: the cell would accept a program that is illegal in
memory.
Run from the repository root: `lake env lean tests/roadmap/air-semantics/PackedLocalCounterexample.lean`.
-/

open Zig

/-- The bytes of a local that nothing has set. -/
def unset (n : Nat) : Array Byte := Array.replicate n .undef

/-- The padded host of 3 bytes in 4, after stores of `a` to the bits 0 to 7 and `b` to the bits 8 to 23. -/
def padded (o : ByteOrder) (bs : Array Byte) (a : BitVec 8) (b : BitVec 16) : Array Byte :=
  writeHostExt o 3 (writeHostExt o 3 bs 0 (some a)) 8 (some b)

/-- Both fields are stored, and neither can be read. -/
theorem padded_undefined : [ByteOrder.little, .big].all (fun o =>
    readHostExt o 3 (padded o (unset 4) 5 6) 0 8 == none && readHostExt o 3 (padded o (unset 4) 5 6) 8 16 == none) := by
  decide +kernel

/-- After a store of the whole value (here zero, with its padding) both can. -/
theorem padded_defined : [ByteOrder.little, .big].all (fun o =>
    readHostExt o 3 (padded o (Packed.encodeExt o (0 : BitVec 24)) 5 6) 0 8 == some 5 &&
      readHostExt o 3 (padded o (Packed.encodeExt o (0 : BitVec 24)) 5 6) 8 16 == some 6) := by
  decide +kernel

/-- Fields of `a` and `b` bits in a host without padding, stored into undefined bytes: the bytes of the whole. -/
def plain (o : ByteOrder) (size : Nat) {a b : Nat} (x : BitVec a) (y : BitVec b) : Array Byte :=
  let store {n : Nat} (bs : Array Byte) (off : Nat) (v : BitVec n) := o.arrange (writeField (o.arrange bs) off (some v))
  store (store (unset size) 0 x) a y

def isVal {n : Nat} (r : Result (BitVec n)) (v : BitVec n) : Bool :=
  match r.run with | some (.ok w) => w == v | _ => false

/-- The whole is defined once all fields are: 24 and 32 bits in as many bytes, and 20 bits in 3 bytes. -/
theorem plain_whole : [ByteOrder.little, .big].all (fun o =>
    isVal (intOfBytesOf o 32 (plain o 4 (5 : BitVec 8) (6 : BitVec 24)) false) 0x605 &&
      isVal (intOfBytesOf o 24 (plain o 3 (5 : BitVec 8) (6 : BitVec 16)) false) 0x605 &&
      isVal (intOfBytesOf o 20 (plain o 3 (5 : BitVec 8) (6 : BitVec 12)) false) 0x605) := by
  decide +kernel
