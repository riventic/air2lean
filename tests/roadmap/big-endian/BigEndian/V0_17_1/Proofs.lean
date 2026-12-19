import BigEndian.V0_17_1.S390x.Gen
import BigEndian.V0_17_1.X64.Gen
import ZigLean.EndianLemmas

/-!
# Byte order on the retained translations (T03): Zig 0.17

`BigEndian.V0_17_1.S390x.Gen` and `BigEndian.V0_17_1.X64.Gen` translate the same functions of
`big_endian.zig` from the s390x-linux (big-endian) and x86_64-linux (little-endian) exports of Zig
0.17.1. The AIR is the same except for the profile; the big-endian translation opens
`Zig.BigEndian` and takes the `.big` bit-pointer accesses. These facts are kernel evaluations of
the translations; the native observations of `check.sh --native 0.17.1` agree with every line of
`BigEndian.V0_17_1.<T>.Diff`.

From 0.17 on `@bitCast` is the logical bit order (`docs/bitcast-semantics.md`), the same on both
targets; the byte order shows through memory only (byte views, `extern` aggregates, bit
pointers). Up to 0.16 it reinterprets the memory bytes: `BigEndian.V0_16_0.Proofs`.
-/

open Zig

namespace BigEndian.V0_17_1.Proofs

def runMem {α : Type} (m : Mem) (x : MemM α) : Option (Except Error α) :=
  (Prod.fst <$> x.run m).run

/-- `@bitCast(u32) → [4]u8`: element 0 is the least significant byte, on both targets. -/
theorem u32ToBytes_logical :
    (BigEndian.V0_17_1.S390x.u32ToBytes 0x01020304).run = some (.ok #v[4, 3, 2, 1]) ∧
      (BigEndian.V0_17_1.X64.u32ToBytes 0x01020304).run = some (.ok #v[4, 3, 2, 1]) := by
  decide +kernel

/-- `[4]u8 → u32` inverts it, on both targets. -/
theorem bytesToU32_logical :
    (BigEndian.V0_17_1.S390x.bytesToU32 #v[1, 2, 3, 4]).run = some (.ok 0x04030201) ∧
      (BigEndian.V0_17_1.X64.bytesToU32 #v[1, 2, 3, 4]).run = some (.ok 0x04030201) := by
  decide +kernel

/-- An `f32`'s bytes are its bits in logical order (1.0 is `0x3f800000`). -/
theorem f32ToBytes_logical :
    (BigEndian.V0_17_1.S390x.f32ToBytes ⟨0x3f800000⟩).run = some (.ok #v[0, 0, 0x80, 0x3f]) ∧
      (BigEndian.V0_17_1.X64.f32ToBytes ⟨0x3f800000⟩).run = some (.ok #v[0, 0, 0x80, 0x3f]) := by
  decide +kernel

/-- A packed struct's backing integer `0xdabc` in logical order. -/
theorem packed16ToBytes_logical :
    (BigEndian.V0_17_1.S390x.packed16ToBytes 0xabc 0xd).run = some (.ok #v[0xbc, 0xda]) ∧
      (BigEndian.V0_17_1.X64.packed16ToBytes 0xabc 0xd).run = some (.ok #v[0xbc, 0xda]) := by
  decide +kernel

/-- The memory bytes of an `extern struct { a: u16, b: u16, c: u32 }` (a byte view, as 0.17 has
no `@bitCast` of it): each field in the target's order, at the same offsets. -/
theorem externToBytes_orders :
    runMem (BigEndian.V0_17_1.S390x.mem0 .fresh)
        (BigEndian.V0_17_1.S390x.externToBytes 0x0102 0x0304 0xa1b2c3d4) =
        some (.ok #v[1, 2, 3, 4, 0xa1, 0xb2, 0xc3, 0xd4]) ∧
      runMem (BigEndian.V0_17_1.X64.mem0 .fresh)
        (BigEndian.V0_17_1.X64.externToBytes 0x0102 0x0304 0xa1b2c3d4) =
        some (.ok #v[2, 1, 4, 3, 0xd4, 0xc3, 0xb2, 0xa1]) := by
  decide +kernel

/-- A bit-pointer store into a packed struct in memory, then its bytes, as up to 0.16. -/
theorem setFieldBytes_orders :
    runMem (BigEndian.V0_17_1.S390x.mem0 .fresh) (BigEndian.V0_17_1.S390x.setFieldBytes 0 0xabc) =
        some (.ok #v[0, 0, 0xab, 0xc0]) ∧
      runMem (BigEndian.V0_17_1.X64.mem0 .fresh) (BigEndian.V0_17_1.X64.setFieldBytes 0 0xabc) =
        some (.ok #v[0xc0, 0xab, 0, 0]) := by
  decide +kernel

/-- A bit-pointer load after byte stores, as up to 0.16. -/
theorem fieldFromBytes_orders :
    runMem (BigEndian.V0_17_1.S390x.mem0 .fresh)
        (BigEndian.V0_17_1.S390x.fieldFromBytes 0x12 0x34 0x56 0x78) = some (.ok 0x567) ∧
      runMem (BigEndian.V0_17_1.X64.mem0 .fresh)
        (BigEndian.V0_17_1.X64.fieldFromBytes 0x12 0x34 0x56 0x78) = some (.ok 0x341) := by
  decide +kernel

/-- Every big-endian integer encoding of the translation reads back (`intEncOf_lawful`): a
`u32` stored by the s390x model loads as itself. -/
example (v : BitVec 32) : (intEncOf .big 32).decode ((intEncOf .big 32).encode v) = pure v :=
  (intEncOf_lawful .big 32).decode_encode v

end BigEndian.V0_17_1.Proofs
