import BigEndian.AggBytes.V0_16_0.S390x.Gen
import BigEndian.AggBytes.V0_16_0.Mips64.Gen
import BigEndian.AggBytes.V0_16_0.X64.Gen

/-!
# T03: the bytes of aggregates in memory

`agg_bytes.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the files of 0.16.0, 0.15.2 and 0.14.1 are it with that version's names
(`scripts/fixtures.py instance`). An optional, a tagged union and an auto-layout struct are stored
and read back byte by byte: a payload's bytes are at the target's byte order and at the exported
offsets (the auto struct `{ a: u8, b: u32, c: u16 }` puts `b` at 0, `c` at 4, `a` at 6), a flag or
a tag byte is its own integer, and stored bytes read back as an optional or a union. Each value is
the one `agg_bytes.zig`'s native test expects on that target (`check.sh --native`).
-/

namespace BigEndian.AggBytes.V0_16_0.Proofs

open Zig BigEndian.AggBytes.V0_16_0

def x32 : BitVec 32 := 0x01020304
def x64 : BitVec 64 := 0x0102030405060708
/-- The big-endian bytes of `x32`, `x64`, `0x0102` and `0x0506`. -/
def be32 : Vector (BitVec 8) 4 := #v[1, 2, 3, 4]
def be64 : Vector (BitVec 8) 8 := #v[1, 2, 3, 4, 5, 6, 7, 8]
def be16 : Vector (BitVec 8) 2 := #v[1, 2]
def beC : Vector (BitVec 8) 2 := #v[5, 6]

/-- A function's result from the fresh memory of each target. -/
def runS {α : Type} (m : MemM α) := (m.run' (S390x.mem0 .fresh)).run
def runM {α : Type} (m : MemM α) := (m.run' (Mips64.mem0 .fresh)).run
def runX {α : Type} (m : MemM α) := (m.run' (X64.mem0 .fresh)).run

/-! ## s390x-linux (big endian) -/

theorem bytes_s390x :
    (∀ k ∈ List.range 4,
      runS (S390x.optionalByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.unionByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 8, runS (S390x.optional64Byte x64 (k : BitVec 64)) = some (.ok be64[k]!)) ∧
    (∀ k ∈ List.range 2,
      runS (S390x.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16[k]!) ∧
      runS (S390x.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC[k]!)) := by
  decide +kernel

/-- The flag and tag bytes, and stored bytes read back. -/
theorem flags_s390x :
    runS (S390x.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runS (S390x.optionalByte x32 true 4) = some (.ok 1) ∧
    runS (S390x.optionalByte x32 false 4) = some (.ok 0) ∧
    runS (S390x.optional64Byte x64 8) = some (.ok 1) ∧
    runS (S390x.unionByte x32 true 4) = some (.ok 0) ∧
    runS (S390x.unionByte 0x0102 false 4) = some (.ok 1) ∧
    runS (S390x.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runS (S390x.optionalFromBytes 1 2 3 4 1) = some (.ok x32) ∧
    runS (S390x.optionalFromBytes 1 2 3 4 0) = some (.ok 7) ∧
    runS (S390x.unionFromBytes 1 2 3 4 0) = some (.ok x32) ∧
    runS (S390x.unionFromBytes 1 2 3 4 1) = some (.ok 9) := by
  decide +kernel

/-! ## mips64-linux (big endian) -/

theorem bytes_mips64 :
    (∀ k ∈ List.range 4,
      runM (Mips64.optionalByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.unionByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 8, runM (Mips64.optional64Byte x64 (k : BitVec 64)) = some (.ok be64[k]!)) ∧
    (∀ k ∈ List.range 2,
      runM (Mips64.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16[k]!) ∧
      runM (Mips64.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC[k]!)) := by
  decide +kernel

theorem flags_mips64 :
    runM (Mips64.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runM (Mips64.optionalByte x32 true 4) = some (.ok 1) ∧
    runM (Mips64.optionalByte x32 false 4) = some (.ok 0) ∧
    runM (Mips64.optional64Byte x64 8) = some (.ok 1) ∧
    runM (Mips64.unionByte x32 true 4) = some (.ok 0) ∧
    runM (Mips64.unionByte 0x0102 false 4) = some (.ok 1) ∧
    runM (Mips64.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runM (Mips64.optionalFromBytes 1 2 3 4 1) = some (.ok x32) ∧
    runM (Mips64.optionalFromBytes 1 2 3 4 0) = some (.ok 7) ∧
    runM (Mips64.unionFromBytes 1 2 3 4 0) = some (.ok x32) ∧
    runM (Mips64.unionFromBytes 1 2 3 4 1) = some (.ok 9) := by
  decide +kernel

/-! ## x86_64-linux (little endian): every payload's bytes reversed -/

theorem bytes_x64 :
    (∀ k ∈ List.range 4,
      runX (X64.optionalByte x32 true (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.unionByte x32 true (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32.reverse[k]!)) ∧
    (∀ k ∈ List.range 8, runX (X64.optional64Byte x64 (k : BitVec 64)) = some (.ok be64.reverse[k]!)) ∧
    (∀ k ∈ List.range 2,
      runX (X64.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16.reverse[k]!) ∧
      runX (X64.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC.reverse[k]!)) := by
  decide +kernel

theorem flags_x64 :
    runX (X64.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runX (X64.optionalByte x32 true 4) = some (.ok 1) ∧
    runX (X64.optionalByte x32 false 4) = some (.ok 0) ∧
    runX (X64.optional64Byte x64 8) = some (.ok 1) ∧
    runX (X64.unionByte x32 true 4) = some (.ok 0) ∧
    runX (X64.unionByte 0x0102 false 4) = some (.ok 1) ∧
    runX (X64.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runX (X64.optionalFromBytes 4 3 2 1 1) = some (.ok x32) ∧
    runX (X64.optionalFromBytes 4 3 2 1 0) = some (.ok 7) ∧
    runX (X64.unionFromBytes 4 3 2 1 0) = some (.ok x32) ∧
    runX (X64.unionFromBytes 4 3 2 1 1) = some (.ok 9) := by
  decide +kernel

end BigEndian.AggBytes.V0_16_0.Proofs
