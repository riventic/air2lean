import BigEndian.PackedBits.V0_14_1.S390x.Gen
import BigEndian.PackedBits.V0_14_1.Mips64.Gen
import BigEndian.PackedBits.V0_14_1.X64.Gen

/-!
# T03: packed unions and packed structs with a float field at both byte orders

`packed_bits.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the older versions use the same proofs with their own namespaces (`scripts/fixtures.py
instance`). A packed union is its backing integer in memory, every field at its low bits, and a
packed struct with a float field is its backing integer with a NaN's bits undefined, both at the
profile's order. Each value below is the one `packed_bits.zig`'s native test expects on that
target (`check.sh --native`), and a NaN field's bytes are undefined (`.unspecified`): the model's
NaN stands for every NaN (`docs/floats.md` §NaN). The padding of a `u12` union's partly used byte
is version-dependent (zero-extended by a 0.17.1 store, undefined up to 0.16.0,
`Zig.intEncExt`), so only its low byte is stated.
-/

namespace BigEndian.PackedBits.V0_14_1.Proofs

open Zig BigEndian.PackedBits.V0_14_1

/-- `1.0 : f16`. -/
def one : F16 := ⟨0x3c00⟩

/-- A quiet NaN `f16`. -/
def nan : F16 := ⟨0x7e00⟩

/-- Byte stores through field pointers bypass the generated whole-value accessor.
Check both the accessor and packed conversion on the same asymmetric bytes. -/
theorem union_accessors :
    let bytes : Vector Zig.Byte 2 := #v[.int 0x12, .int 0x34]
    (S390x.U.get_a ⟨bytes⟩).run = some (.ok 0x1234) ∧
    Zig.Packed.toBits (⟨bytes⟩ : S390x.U) = (0x1234 : BitVec 16) ∧
    (Mips64.U.get_a ⟨bytes⟩).run = some (.ok 0x1234) ∧
    Zig.Packed.toBits (⟨bytes⟩ : Mips64.U) = (0x1234 : BitVec 16) ∧
    (X64.U.get_a ⟨bytes⟩).run = some (.ok 0x3412) ∧
    Zig.Packed.toBits (⟨bytes⟩ : X64.U) = (0x3412 : BitVec 16) := by
  decide +kernel

/-! ## s390x-linux (big endian) -/

/-- A union's bytes are its backing integer's, most significant first; a field read takes its
low bits; a write through the low half's bit-pointer keeps the high half. -/
theorem union_s390x :
    ((S390x.unionBytes 0x1234).run' (S390x.mem0 .fresh)).run = some (.ok #v[0x12, 0x34]) ∧
    ((S390x.unionFromBytes #v[0x12, 0x34]).run' (S390x.mem0 .fresh)).run = some (.ok 0x1234) ∧
    ((S390x.unionLow 0x1234 : MemM _).run' (S390x.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((S390x.unionWriteLow 0x1234 0xab).run' (S390x.mem0 .fresh)).run = some (.ok 0x12ab) ∧
    ((S390x.halfBytes one).run' (S390x.mem0 .fresh)).run = some (.ok #v[0x3c, 0x00]) := by
  decide +kernel

/-- A `u12` union: the low byte last, after the partly used byte. -/
theorem nibble_s390x :
    ((S390x.nibbleByte 0xabc 1).run' (S390x.mem0 .fresh)).run = some (.ok 0xbc) := by
  decide +kernel

/-- A packed struct with a float field: field 0 (the float) in the last bytes; stored whole, a
NaN's bytes are undefined and the other fields' bytes are not. -/
theorem struct_s390x :
    ((S390x.structBytes one 0x56 0x78).run' (S390x.mem0 .fresh)).run =
      some (.ok #v[0x78, 0x56, 0x3c, 0x00]) ∧
    ((S390x.structFromBytes #v[0x11, 0x22, 0x33, 0x44]).run' (S390x.mem0 .fresh)).run =
      some (.ok 0x22) ∧
    ((S390x.structStore { h := one, x := 0x56, y := 0x78 } 1).run' (S390x.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((S390x.structStore { h := nan, x := 0x56, y := 0x78 } 1).run' (S390x.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((S390x.structStore { h := nan, x := 0x56, y := 0x78 } 2).run' (S390x.mem0 .fresh)).run =
      some (.error .unspecified) := by
  decide +kernel

/-- A packed struct holding a packed union, through bit-pointers and stored whole. -/
theorem nested_s390x :
    ((S390x.nestedBytes 0x1234 0x56).run' (S390x.mem0 .fresh)).run =
      some (.ok #v[0x77, 0x56, 0x12, 0x34]) ∧
    ((S390x.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 3).run'
      (S390x.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((S390x.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 1).run'
      (S390x.mem0 .fresh)).run = some (.ok 0x56) := by
  decide +kernel

/-! ## mips64-linux (big endian) -/

theorem union_mips64 :
    ((Mips64.unionBytes 0x1234).run' (Mips64.mem0 .fresh)).run = some (.ok #v[0x12, 0x34]) ∧
    ((Mips64.unionFromBytes #v[0x12, 0x34]).run' (Mips64.mem0 .fresh)).run = some (.ok 0x1234) ∧
    ((Mips64.unionLow 0x1234 : MemM _).run' (Mips64.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((Mips64.unionWriteLow 0x1234 0xab).run' (Mips64.mem0 .fresh)).run = some (.ok 0x12ab) ∧
    ((Mips64.halfBytes one).run' (Mips64.mem0 .fresh)).run = some (.ok #v[0x3c, 0x00]) := by
  decide +kernel

theorem nibble_mips64 :
    ((Mips64.nibbleByte 0xabc 1).run' (Mips64.mem0 .fresh)).run = some (.ok 0xbc) := by
  decide +kernel

theorem struct_mips64 :
    ((Mips64.structBytes one 0x56 0x78).run' (Mips64.mem0 .fresh)).run =
      some (.ok #v[0x78, 0x56, 0x3c, 0x00]) ∧
    ((Mips64.structFromBytes #v[0x11, 0x22, 0x33, 0x44]).run' (Mips64.mem0 .fresh)).run =
      some (.ok 0x22) ∧
    ((Mips64.structStore { h := one, x := 0x56, y := 0x78 } 1).run' (Mips64.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((Mips64.structStore { h := nan, x := 0x56, y := 0x78 } 1).run' (Mips64.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((Mips64.structStore { h := nan, x := 0x56, y := 0x78 } 2).run' (Mips64.mem0 .fresh)).run =
      some (.error .unspecified) := by
  decide +kernel

theorem nested_mips64 :
    ((Mips64.nestedBytes 0x1234 0x56).run' (Mips64.mem0 .fresh)).run =
      some (.ok #v[0x77, 0x56, 0x12, 0x34]) ∧
    ((Mips64.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 3).run'
      (Mips64.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((Mips64.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 1).run'
      (Mips64.mem0 .fresh)).run = some (.ok 0x56) := by
  decide +kernel

/-! ## x86_64-linux (little endian) -/

theorem union_x64 :
    ((X64.unionBytes 0x1234).run' (X64.mem0 .fresh)).run = some (.ok #v[0x34, 0x12]) ∧
    ((X64.unionFromBytes #v[0x12, 0x34]).run' (X64.mem0 .fresh)).run = some (.ok 0x3412) ∧
    ((X64.unionLow 0x1234 : MemM _).run' (X64.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((X64.unionWriteLow 0x1234 0xab).run' (X64.mem0 .fresh)).run = some (.ok 0x12ab) ∧
    ((X64.halfBytes one).run' (X64.mem0 .fresh)).run = some (.ok #v[0x00, 0x3c]) := by
  decide +kernel

theorem nibble_x64 :
    ((X64.nibbleByte 0xabc 0).run' (X64.mem0 .fresh)).run = some (.ok 0xbc) := by
  decide +kernel

theorem struct_x64 :
    ((X64.structBytes one 0x56 0x78).run' (X64.mem0 .fresh)).run =
      some (.ok #v[0x00, 0x3c, 0x56, 0x78]) ∧
    ((X64.structFromBytes #v[0x11, 0x22, 0x33, 0x44]).run' (X64.mem0 .fresh)).run =
      some (.ok 0x33) ∧
    ((X64.structStore { h := one, x := 0x56, y := 0x78 } 2).run' (X64.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((X64.structStore { h := nan, x := 0x56, y := 0x78 } 2).run' (X64.mem0 .fresh)).run =
      some (.ok 0x56) ∧
    ((X64.structStore { h := nan, x := 0x56, y := 0x78 } 1).run' (X64.mem0 .fresh)).run =
      some (.error .unspecified) := by
  decide +kernel

theorem nested_x64 :
    ((X64.nestedBytes 0x1234 0x56).run' (X64.mem0 .fresh)).run =
      some (.ok #v[0x34, 0x12, 0x56, 0x77]) ∧
    ((X64.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 0).run'
      (X64.mem0 .fresh)).run = some (.ok 0x34) ∧
    ((X64.nestedStore { u := Packed.ofBits 0x1234, z := 0x56, w := 0x77 } 2).run'
      (X64.mem0 .fresh)).run = some (.ok 0x56) := by
  decide +kernel

end BigEndian.PackedBits.V0_14_1.Proofs
